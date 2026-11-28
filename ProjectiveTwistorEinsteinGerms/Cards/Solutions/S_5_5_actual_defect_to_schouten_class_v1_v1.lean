module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_trial_ray_ode_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_h1_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_realize_tensor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_lift_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_ray_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_uniform_sources_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_5_actual_defect_to_schouten_class_v1` (Section 5, Theorem 5.5, v1)

Completely non-circular identification of the Čech cohomology class of the actual optical defect
`trialActualDefectCochain N (strictTrialRebundle trial_d T_read) (n + 2)` with the trace-free
Hessian quotient class `[ft3TrialSchoutenOf N g_trial (n + 2)]` in `D5Q (n + 2)`:

1. Explicit four-chart flat contact geometry bridge (`trialK5Chart`, `trialFlatSkyPoint`,
   `ft2RayBase`, `ft2RayDir`, `k5Transition`, `k5Multiplier`, `ft2HitTime`).
2. Analyticity of `trialActualDefectScalar` at `0` via `T_5_5_trial_ray_ode_defect_v1` and
   `T_holo_interval_integral_fderiv` + `T_holo_osgood`, plus exact radial Taylor coefficient
   extraction under the integral sign (`T_c_1_spatial_radial_eval` + `T_5_ft3_trial_schouten_v1`).
3. Polynomial Fundamental Theorem of Calculus identifying the extracted 1-cochain `r_m` identically
   on every overlap `p1p1Overlap R s t` with `wDelta (wTrialPrimitive A_m.1) s t`.
4. Transfer of `WKernelZ1`, `WConnects`, `T_5_weighted_h1_equiv`, `T_5_symbol_correction`, and
   `T_5_weighted_lift_comparison` to `r_m`.
5. Conformal trial-density lift independence under `d₁ ↦ d₁ + ε^(N + 1) f` via
   `T_5_ft13_linearized_curvature_v1` (3) and `d5HessImage`.
6. Integration with Block I-A (`T_5_9_family_s4_uniform_sources_v1`).
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter Set
open ActualSpinTaylor MultiParameterNativeJets ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

private class TrialClassHyp (P : Prop) : Prop where
  out : P

private abbrev t55c_hRayODE [h : TrialClassHyp T_5_5_trial_ray_ode_defect_v1] :
    T_5_5_trial_ray_ode_defect_v1 := h.out
private abbrev t55c_hJC [h : TrialClassHyp T_5_ft14_step_jet_calculus_v1] :
    T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev t55c_hFT3 [h : TrialClassHyp T_5_ft3_trial_schouten_v1] :
    T_5_ft3_trial_schouten_v1 := h.out
private abbrev t55c_hH1 [h : TrialClassHyp T_5_weighted_h1_equiv] :
    T_5_weighted_h1_equiv := h.out
private abbrev t55c_hRealize [h : TrialClassHyp T_5_weighted_realize_tensor] :
    T_5_weighted_realize_tensor := h.out
private abbrev t55c_hLiftCmp [h : TrialClassHyp T_5_weighted_lift_comparison] :
    T_5_weighted_lift_comparison := h.out
private abbrev t55c_hOverlap [h : TrialClassHyp T_5_weighted_overlap] :
    T_5_weighted_overlap := h.out
private abbrev t55c_hRayTrans [h : TrialClassHyp T_5_weighted_ray_transition] :
    T_5_weighted_ray_transition := h.out
private abbrev t55c_hDoublePrim [h : TrialClassHyp T_5_double_primitive] :
    T_5_double_primitive := h.out
private abbrev t55c_hRayDeriv [h : TrialClassHyp T_5_trial_ray_derivative] :
    T_5_trial_ray_derivative := h.out
private abbrev t55c_hSym [h : TrialClassHyp T_5_symbol_correction] :
    T_5_symbol_correction := h.out
private abbrev t55c_hLinCurv [h : TrialClassHyp T_5_ft13_linearized_curvature_v1] :
    T_5_ft13_linearized_curvature_v1 := h.out
private abbrev t55c_hBlockIA [h : TrialClassHyp T_5_9_family_s4_uniform_sources_v1] :
    T_5_9_family_s4_uniform_sources_v1 := h.out
private abbrev t55c_hAmpSD [h : TrialClassHyp T_6_amp_coeff_spatial_deriv] :
    T_6_amp_coeff_spatial_deriv := h.out
private abbrev t55c_hRadial [h : TrialClassHyp T_c_1_spatial_radial_eval] :
    T_c_1_spatial_radial_eval := h.out
private abbrev t55c_hIntFDeriv [h : TrialClassHyp T_holo_interval_integral_fderiv] :
    T_holo_interval_integral_fderiv := h.out
private abbrev t55c_hOsgood [h : TrialClassHyp T_holo_osgood] :
    T_holo_osgood := h.out

/-! ## Section 1: Four-chart flat contact geometry bridge -/

private theorem t55c_ft2Sign_sq (c : K5Chart) : ft2Sign c * ft2Sign c = 1 := by
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> norm_num [ft2Sign]

private theorem t55c_pivot_eq (s : P1P1Chart) :
    (p1Other (trialK5Chart s).2, p1Other (trialK5Chart s).1) = wPivot s := by
  rcases s with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> rfl

private theorem t55c_fderiv_ft2FlatScalar (c : K5Chart) (x : MPt) (q : K5Dir) :
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 0 1) =
      x (p1Other c.2, p1Hat c.1) + q 1 * x (p1Other c.2, p1Other c.1) ∧
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 1 1) =
      x (p1Hat c.2, p1Other c.1) + q 0 * x (p1Other c.2, p1Other c.1) := by
  let x00 := x (p1Hat c.2, p1Hat c.1)
  let x10 := x (p1Other c.2, p1Hat c.1)
  let x01 := x (p1Hat c.2, p1Other c.1)
  let x11 := x (p1Other c.2, p1Other c.1)
  let p0 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  let p1 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
  have hp0 : HasFDerivAt (fun v : K5Dir => v 0) p0 q := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : K5Dir => v 1) p1 q := p1.hasFDerivAt
  have h1 : HasFDerivAt (fun v : K5Dir => x00 + v 0 * x10) (x10 • p0) q := by
    have h := (hp0.mul_const x10).const_add x00
    simpa only [smul_eq_mul, mul_comm] using h
  have h2 : HasFDerivAt (fun v : K5Dir => v 1 * x01) (x01 • p1) q := by
    have h := hp1.mul_const x01
    simpa only [smul_eq_mul, mul_comm] using h
  have h3 : HasFDerivAt (fun v : K5Dir => v 0 * v 1 * x11)
      (x11 • (q 0 • p1 + q 1 • p0)) q :=
    (hp0.mul hp1).mul_const x11
  have htot : HasFDerivAt (ft2FlatScalar c x)
      ((x10 • p0 + x01 • p1) + x11 • (q 0 • p1 + q 1 • p0)) q := by
    show HasFDerivAt (fun v : K5Dir => (x00 + v 0 * x10 + v 1 * x01) + v 0 * v 1 * x11) _ q
    exact (h1.add h2).add h3
  rw [htot.fderiv]
  constructor
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
    ring
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul]
    ring

private theorem t55c_trialFlatSkyPoint_explicit (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    let j := trialK5Chart s
    trialFlatSkyPoint s p x =
      ![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
        x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
        -p.1,
        -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
        -p.2] := by
  intro j
  obtain ⟨hf0, hf1⟩ := t55c_fderiv_ft2FlatScalar j x ![-p.1, -p.2]
  funext k
  fin_cases k
  · simp [trialFlatSkyPoint, k5Jet1, ft2FlatScalar, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1]
  · simp [trialFlatSkyPoint, k5Jet1, j, hf1]; ring
  · simp [trialFlatSkyPoint, k5Jet1]

private theorem t55c_trialFlatSkyPoint_zero (s : P1P1Chart) (p : ℂ × ℂ) :
    trialFlatSkyPoint s p 0 = ![0, 0, -p.1, 0, -p.2] := by
  rw [t55c_trialFlatSkyPoint_explicit]
  funext k; fin_cases k <;> simp

private theorem t55c_trialFlatSkyPoint_continuous (s : P1P1Chart) (p : ℂ × ℂ) :
    Continuous (trialFlatSkyPoint s p) := by
  rw [continuous_pi_iff]
  intro k
  let j := trialK5Chart s
  have heq : (fun x : MPt => trialFlatSkyPoint s p x k) =
      fun x : MPt =>
        (![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
          x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
          -p.1,
          -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
          -p.2] : P9Pt) k := funext fun x => congrFun (t55c_trialFlatSkyPoint_explicit s p x) k
  rw [heq]
  fin_cases k
  · exact (continuous_apply (p1Hat j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Hat j.2, p1Other j.1)))
  · exact (continuous_apply (p1Other j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))
  · exact continuous_const
  · exact ((continuous_apply (p1Hat j.2, p1Other j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))).neg
  · exact continuous_const

private theorem t55c_rayDir_eq (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    ft2RayDir (trialK5Chart s) (trialFlatSkyPoint s p x) =
      ft2Sign (trialK5Chart s) • wNullFrame s p := by
  rcases s with ⟨s1, s2⟩
  funext a
  rcases a with ⟨a1, a2⟩
  rw [t55c_trialFlatSkyPoint_explicit]
  cases s1 <;> cases s2 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [trialK5Chart, ft2RayDir, ft2Coord, ft2Sign, wNullFrame, wSpin, p1Hat, p1Other]

private theorem t55c_rayBase_eq (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    ft2RayBase (trialK5Chart s) (trialFlatSkyPoint s p x) =
      x - x (wPivot s) • wNullFrame s p := by
  rcases s with ⟨s1, s2⟩
  funext a
  rcases a with ⟨a1, a2⟩
  rw [t55c_trialFlatSkyPoint_explicit]
  cases s1 <;> cases s2 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [trialK5Chart, ft2RayBase, ft2Coord, wPivot, wNullFrame, wSpin, p1Hat, p1Other] <;> ring

private theorem t55c_k5Transition_eq (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt)
    (h1 : s.1 ≠ t.1 → p.1 ≠ 0) (h2 : s.2 ≠ t.2 → p.2 ≠ 0) :
    k5Transition (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t (p1p1Coord s t p) x) =
      trialFlatSkyPoint s p x := by
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  funext k
  rw [t55c_trialFlatSkyPoint_explicit, t55c_trialFlatSkyPoint_explicit]
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2
  all_goals
    fin_cases k <;>
      simp [k5Transition, k5FlipKappa, k5FlipPi, trialK5Chart, p1p1Coord, p1FactorCoord,
        p1Hat, p1Other, div_eq_mul_inv] at h1 h2 ⊢ <;>
      (try field_simp) <;> try ring

private theorem t55c_wNullFrame_transition (s t : P1P1Chart) (p : ℂ × ℂ)
    (h1 : s.1 ≠ t.1 → p.1 ≠ 0) (h2 : s.2 ≠ t.2 → p.2 ≠ 0) :
    wNullFrame s p = p1p1Mult 1 1 s t p • wNullFrame t (p1p1Coord s t p) := by
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  funext a
  rcases a with ⟨a1, a2⟩
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2
  all_goals
    fin_cases a1 <;> fin_cases a2 <;>
      simp [wNullFrame, wSpin, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord] at h1 h2 ⊢ <;>
      field_simp

private theorem t55c_k5Multiplier_eq (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt)
    (h1 : s.1 ≠ t.1 → p.1 ≠ 0) (h2 : s.2 ≠ t.2 → p.2 ≠ 0) :
    k5Multiplier (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t (p1p1Coord s t p) x) =
      ft2Sign (trialK5Chart t) * ft2Sign (trialK5Chart s) * p1p1Mult 1 1 s t p := by
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  rw [t55c_trialFlatSkyPoint_explicit]
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
    simp [k5Multiplier, trialK5Chart, ft2Sign, p1p1Mult, p1FactorMult, p1p1Coord,
      p1FactorCoord] at h1 h2 ⊢ <;> ring

private theorem t55c_hitTime_and_ray_eq [TrialClassHyp T_5_weighted_ray_transition]
    (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt)
    (h1 : s.1 ≠ t.1 → p.1 ≠ 0) (h2 : s.2 ≠ t.2 → p.2 ≠ 0) :
    let p_t := p1p1Coord s t p
    let k_t := wNullFrame t p_t
    let k_s := wNullFrame s p
    let y_i : MPt := x - x (wPivot t) • k_t
    let y_j : MPt := x - x (wPivot s) • k_s
    let τ_w : ℂ := y_j (wPivot t)
    ft2HitTime (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t p_t x) =
      ft2Sign (trialK5Chart t) * τ_w ∧
    y_i (wPivot t) = 0 ∧
    y_j (wPivot s) = 0 ∧
    wHitPoint y_i k_t τ_w = y_j ∧
    wHitPoint y_j k_s (x (wPivot s)) = x ∧
    ∀ u : ℂ,
      ft2RayPoint (trialK5Chart t) (trialFlatSkyPoint t p_t x)
        (u * ft2HitTime (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t p_t x)) =
      wHitPoint y_i k_t (u * τ_w) := by
  intro p_t k_t k_s y_i y_j τ_w
  have hkt1 : k_t (wPivot t) = 1 := t55c_hRayTrans.1 t p_t
  have hks1 : k_s (wPivot s) = 1 := t55c_hRayTrans.1 s p
  have hhit : ft2HitTime (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t p_t x) =
      ft2Sign (trialK5Chart t) * τ_w := by
    unfold ft2HitTime
    rw [t55c_k5Transition_eq s t p x h1 h2, t55c_pivot_eq t]
    simp only [ft2RayPoint, zero_smul, add_zero, t55c_rayBase_eq]
    rfl
  have hyi0 : y_i (wPivot t) = 0 := by
    simp only [y_i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkt1, mul_one, sub_self]
  have hyj0 : y_j (wPivot s) = 0 := by
    simp only [y_j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hks1, mul_one, sub_self]
  have hhit_ij : wHitPoint y_i k_t τ_w = y_j := by
    have htr := t55c_wNullFrame_transition s t p h1 h2
    have hτ : τ_w = x (wPivot t) - x (wPivot s) * p1p1Mult 1 1 s t p := by
      dsimp only [τ_w, y_j, k_s]
      rw [htr]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show wNullFrame t (p1p1Coord s t p) (wPivot t) = 1 from hkt1]
      ring
    funext a
    simp only [wHitPoint, y_i, y_j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hτ, k_s, htr]
    ring
  have hhit_jx : wHitPoint y_j k_s (x (wPivot s)) = x := by
    funext a
    simp only [wHitPoint, y_j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hhit, hyi0, hyj0, hhit_ij, hhit_jx, fun u => ?_⟩
  funext a
  simp only [ft2RayPoint, t55c_rayBase_eq, t55c_rayDir_eq, hhit, wHitPoint,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : ft2Sign (trialK5Chart t) * ft2Sign (trialK5Chart t) = 1 := t55c_ft2Sign_sq _
  calc y_i a + u * (ft2Sign (trialK5Chart t) * τ_w) * (ft2Sign (trialK5Chart t) * k_t a)
      = y_i a + u * τ_w * (ft2Sign (trialK5Chart t) * ft2Sign (trialK5Chart t)) * k_t a := by ring
    _ = y_i a + u * τ_w * k_t a := by rw [hsq, mul_one]

private theorem t55c_skyPoint_zero_mem_overlap [TrialClassHyp T_5_weighted_overlap]
    {N : ℕ} (trial_d : GenerationStage (N + 1)) {R δ : ℝ}
    (hFin : IsFiniteContactStage trial_d) (hR : 1 < R) (hδ : 0 < δ)
    (htube : ∀ c : K5Chart, k5Tube δ R ⊆ trial_d.chart c)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) :
    trialFlatSkyPoint t (p1p1Coord s t p) 0 ∈ trial_d.overlap (trialK5Chart t) (trialK5Chart s) := by
  obtain ⟨hp_dom, hpt_dom, h1, h2, -⟩ := t55c_hOverlap R s t p hR hp
  let p_t := p1p1Coord s t p
  let z0 := trialFlatSkyPoint t p_t 0
  have hz0_eq : z0 = ![0, 0, -p_t.1, 0, -p_t.2] := t55c_trialFlatSkyPoint_zero t p_t
  have hz0_tube : z0 ∈ k5Tube δ R := by
    rw [hz0_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hδ
    · simpa using hδ
    · simpa using hδ
    · simpa [norm_neg] using hpt_dom.1.1
    · simpa [norm_neg] using hpt_dom.2.1
  have hz0_sky : z0 ∈ k5Sky := by
    rw [hz0_eq]; exact ⟨rfl, rfl, rfl⟩
  have hz0_ov : z0 ∈ k5Overlap (trialK5Chart t) (trialK5Chart s) := by
    rw [hz0_eq]
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hs2 : s.2 ≠ t.2 := by
        intro heq; exact hne (by simp [trialK5Chart, heq])
      have hp2 : p.2 ≠ 0 := h2 hs2
      have hpt2 : p_t.2 = p.2⁻¹ := by simp [p_t, p1p1Coord, p1FactorCoord, hs2]
      simp [hpt2, hp2]
    · have hs1 : s.1 ≠ t.1 := by
        intro heq; exact hne (by simp [trialK5Chart, heq])
      have hp1 : p.1 ≠ 0 := h1 hs1
      have hpt1 : p_t.1 = p.1⁻¹ := by simp [p_t, p1p1Coord, p1FactorCoord, hs1]
      simp [hpt1, hp1]
  have hztgt_tube : k5Transition (trialK5Chart t) (trialK5Chart s) z0 ∈ k5Tube δ R := by
    change k5Transition (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t p_t 0) ∈ k5Tube δ R
    rw [t55c_k5Transition_eq s t p 0 h1 h2, t55c_trialFlatSkyPoint_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hδ
    · simpa using hδ
    · simpa using hδ
    · simpa [norm_neg] using hp_dom.1.1
    · simpa [norm_neg] using hp_dom.2.1
  exact hFin.2.2.2.1 (trialK5Chart t) (trialK5Chart s) z0 (htube _ hz0_tube) hz0_sky hz0_ov
    (htube _ hztgt_tube)

/-! ## Section 2: Taylor coefficient calculus, analyticity, and integral differentiation -/

private theorem t55c_ampTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  simp only [ampTaylorCoeff, smul_eq_mul, iteratedDeriv_const_mul_field]
  ring

private theorem t55c_ampTaylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  simp only [ampTaylorCoeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]

private theorem t55c_ampTaylorCoeff_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) (k : ℕ) :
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

private theorem t55c_ampTaylorCoeff_mul_cauchy {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε * g ε) l =
      ∑ i ∈ Finset.range (l + 1), ampTaylorCoeff f i * ampTaylorCoeff g (l - i) := by
  have hcf : ContDiffAt ℂ l f 0 := (hf.contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le le_top
  have hcg : ContDiffAt ℂ l g 0 := (hg.contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le le_top
  have hmul : iteratedDeriv l (fun ε => f ε * g ε) 0 =
      ∑ i ∈ Finset.range (l + 1),
        (l.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (l - i) g 0 := by
    have hfg : (fun ε => f ε * g ε) = f * g := funext fun _ => rfl
    rw [hfg]
    exact iteratedDeriv_mul hcf hcg
  simp only [ampTaylorCoeff, smul_eq_mul, hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (l.choose i : ℂ) * (i.factorial : ℂ) * ((l - i).factorial : ℂ) = (l.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
  have hne1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hne2 : ((l - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - i))
  have hne3 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hne1, hne2, hne3]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (l - i) g 0) * hch

private theorem t55c_iteratedDeriv_zero (k : ℕ) (x : ℂ) :
    iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) x = 0 := by
  induction k generalizing x with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext ih
    rw [h0, deriv_const]

private theorem t55c_ampTaylorCoeff_id_mul {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    ampTaylorCoeff (fun t : ℂ => t * g t) (m + 1) = ampTaylorCoeff g m := by
  have hid : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  rw [t55c_ampTaylorCoeff_mul_cauchy hid hg (m + 1)]
  rw [Finset.sum_eq_single 1]
  · have h1 : ampTaylorCoeff (fun t : ℂ => t) 1 = 1 := by
      simp [ampTaylorCoeff, iteratedDeriv_one]
    simp [h1]
  · intro i _ hne
    have hi0 : ampTaylorCoeff (fun t : ℂ => t) i = 0 := by
      rcases i with _ | i'
      · simp [ampTaylorCoeff]
      · rcases i' with _ | i''
        · exact absurd rfl hne
        · simp only [ampTaylorCoeff, smul_eq_mul]
          have hder : iteratedDeriv (i'' + 2) (fun t : ℂ => t) 0 = 0 := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have h1 : deriv (fun t : ℂ => t) = fun _ => (1 : ℂ) := funext fun t => (hasDerivAt_id t).deriv
            rw [h1]
            have h2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => (0 : ℂ) := funext fun t => deriv_const t (1 : ℂ)
            rw [h2, t55c_iteratedDeriv_zero]
          rw [hder, mul_zero]
    rw [hi0, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.2 (by omega)) hnot

private theorem t55c_ampTaylorCoeff_sq_mul {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    ampTaylorCoeff (fun t : ℂ => t ^ 2 * g t) (m + 2) = ampTaylorCoeff g m := by
  have hid : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have htg : AnalyticAt ℂ (fun t : ℂ => t * g t) 0 := hid.fun_mul hg
  have he : (fun t : ℂ => t ^ 2 * g t) = fun t => t * (t * g t) := funext fun t => by ring
  rw [he, t55c_ampTaylorCoeff_id_mul htg (m + 1), t55c_ampTaylorCoeff_id_mul hg m]

private theorem t55c_ampTaylorCoeff_comm [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (0, 0)) (k n : ℕ) :
    ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) n =
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => H (ε, t)) n) k := by
  have hiter : ∀ m : ℕ, ∀ {F : ℂ × ℂ → ℂ}, AnalyticAt ℂ F (0, 0) →
      iteratedDeriv m (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) 0 =
        ampTaylorCoeff (fun ε => iteratedDeriv m (fun t => F (ε, t)) 0) k := by
    intro m
    induction m with
    | zero =>
      intro F _
      simp [iteratedDeriv_zero]
    | succ m ih =>
      intro F hF
      let F' : ℂ × ℂ → ℂ := fun p => deriv (fun s => F (p.1, s)) p.2
      have hF' : AnalyticAt ℂ F' (0, 0) := t55c_hJC.2.1.2.1 hF
      have hev : deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) =ᶠ[𝓝 (0 : ℂ)]
          fun t => ampTaylorCoeff (fun ε => F' (ε, t)) k := by
        have hcont : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) 0 :=
          continuousAt_const.prodMk continuousAt_id
        exact (hcont.eventually hF.eventually_analyticAt).mono fun t ht =>
          (t55c_hJC.2.1.2.2.1 ht k).2
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, ih hF']
      have hev2 : (fun ε => iteratedDeriv m (fun t => F' (ε, t)) 0) =
          fun ε => iteratedDeriv (m + 1) (fun t => F (ε, t)) 0 :=
        funext fun ε => by rw [iteratedDeriv_succ']
      rw [hev2]
  calc ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) n
      = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun t => ampTaylorCoeff (fun ε => H (ε, t)) k) 0 := by
          simp only [ampTaylorCoeff, smul_eq_mul]
    _ = (n.factorial : ℂ)⁻¹ * ampTaylorCoeff (fun ε => iteratedDeriv n (fun t => H (ε, t)) 0) k := by
          rw [hiter n hH]
    _ = ampTaylorCoeff (fun ε => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun t => H (ε, t)) 0) k :=
          (t55c_ampTaylorCoeff_const_mul _ _ k).symm
    _ = ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => H (ε, t)) n) k := by
          simp only [ampTaylorCoeff, smul_eq_mul]

private theorem t55c_ampTaylorCoeff_intervalIntegral
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {r : ℝ} (hr : 0 < r) (c : ℝ → ℂ) (hc : ContinuousOn c (Set.Icc 0 1))
    (F : ℂ × ℂ → ℂ)
    (hFA : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ F ((u : ℂ), z))
    (n : ℕ) :
    AnalyticAt ℂ (fun z : ℂ => ∫ u in (0 : ℝ)..1, c u * F ((u : ℂ), z)) 0 ∧
    ampTaylorCoeff (fun z : ℂ => ∫ u in (0 : ℝ)..1, c u * F ((u : ℂ), z)) n =
      ∫ u in (0 : ℝ)..1, c u * ampTaylorCoeff (fun z : ℂ => F ((u : ℂ), z)) n := by
  have hFkA : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) r,
      AnalyticAt ℂ (fun p : ℂ × ℂ => iteratedDeriv k (fun t => F (p.1, t)) p.2) ((u : ℂ), z) := by
    intro k
    induction k with
    | zero =>
      intro u hu z hz
      simpa only [iteratedDeriv_zero] using hFA u hu z hz
    | succ k ih =>
      intro u hu z hz
      have h1 := t55c_hJC.2.1.2.1 (ih u hu z hz)
      simpa only [iteratedDeriv_succ] using h1
  have hcont_k : ∀ k : ℕ, ContinuousOn
      (fun p : ℂ × ℝ => c p.2 * iteratedDeriv k (fun t => F ((p.2 : ℂ), t)) p.1)
      (ball (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro k p hp
    have hA := hFkA k p.2 hp.2 p.1 hp.1
    have hmap : ContinuousWithinAt (fun q : ℂ × ℝ => ((q.2 : ℂ), q.1))
        (ball (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) p :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousWithinAt.prodMk
        continuous_fst.continuousWithinAt
    have hc1 : ContinuousWithinAt (fun q : ℂ × ℝ => c q.2)
        (ball (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) p :=
      (hc p.2 hp.2).comp continuous_snd.continuousWithinAt fun _ hq => hq.2
    have hF_c : ContinuousWithinAt
        (fun q : ℂ × ℝ => iteratedDeriv k (fun t => F ((q.2 : ℂ), t)) q.1)
        (ball (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) p :=
      ContinuousWithinAt.comp
        (g := fun q : ℂ × ℂ => iteratedDeriv k (fun t => F (q.1, t)) q.2)
        (f := fun q : ℂ × ℝ => ((q.2 : ℂ), q.1))
        (hA.continuousAt.continuousWithinAt (s := Set.univ)) hmap (Set.mapsTo_univ _ _)
    exact hc1.mul hF_c
  have hdiff_k : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun z : ℂ => c u * iteratedDeriv k (fun t => F ((u : ℂ), t)) z)
        (ball (0 : ℂ) r) := by
    intro k u hu z hz
    have hA : AnalyticAt ℂ (fun t => iteratedDeriv k (fun s => F ((u : ℂ), s)) t) z :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ => iteratedDeriv k (fun s => F (p.1, s)) p.2)
        (f := fun t => ((u : ℂ), t)) (hFkA k u hu z hz) (analyticAt_const.prod analyticAt_id)
    exact (differentiableAt_const (c u)).mul hA.differentiableAt |>.differentiableWithinAt
  have hiter : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      iteratedDeriv k (fun t : ℂ => ∫ u in (0 : ℝ)..1, c u * F ((u : ℂ), t)) z =
        ∫ u in (0 : ℝ)..1, c u * iteratedDeriv k (fun t => F ((u : ℂ), t)) z := by
    intro k
    induction k with
    | zero =>
      intro z _
      simp only [iteratedDeriv_zero]
    | succ k ih =>
      intro z hz
      have hIntD := t55c_hIntFDeriv ℂ (ball (0 : ℂ) r)
        (fun t u => c u * iteratedDeriv k (fun s => F ((u : ℂ), s)) t) 0 1
        isOpen_ball zero_le_one (hcont_k k) (hdiff_k k)
      have hev : iteratedDeriv k (fun t : ℂ => ∫ u in (0 : ℝ)..1, c u * F ((u : ℂ), t))
          =ᶠ[𝓝 z] fun t : ℂ => ∫ u in (0 : ℝ)..1, c u * iteratedDeriv k (fun s => F ((u : ℂ), s)) t :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun t ht => ih t ht
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hfd := hIntD.2 z hz 1
      change deriv (fun y : ℂ => ∫ u in (0 : ℝ)..1,
          c u * iteratedDeriv k (fun s => F ((u : ℂ), s)) y) z =
        ∫ u in (0 : ℝ)..1, deriv (fun y : ℂ =>
          c u * iteratedDeriv k (fun s => F ((u : ℂ), s)) y) z at hfd
      rw [hfd]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [deriv_const_mul_field, iteratedDeriv_succ]
  have hDiff0 : DifferentiableOn ℂ (fun z : ℂ => ∫ u in (0 : ℝ)..1, c u * F ((u : ℂ), z))
      (ball (0 : ℂ) r) := by
    have h0 := (t55c_hIntFDeriv ℂ (ball (0 : ℂ) r)
      (fun t u => c u * iteratedDeriv 0 (fun s => F ((u : ℂ), s)) t) 0 1
      isOpen_ball zero_le_one (hcont_k 0) (hdiff_k 0)).1
    simpa only [iteratedDeriv_zero] using h0
  refine ⟨t55c_hOsgood ℂ (ball (0 : ℂ) r) _ isOpen_ball hDiff0 0 (mem_ball_self hr), ?_⟩
  simp only [ampTaylorCoeff, smul_eq_mul, hiter n 0 (mem_ball_self hr),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => by ring

private theorem t55c_ricci_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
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

private theorem t55c_schouten_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, y) := by
  have htr : AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, y) := by
    unfold generationEinsteinTrace
    exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a d).fun_mul
          (t55c_ricci_joint_analyticAt g y hg hdet a d)).div_const
  unfold generationTraceFreeSchouten
  exact ((t55c_ricci_joint_analyticAt g y hg hdet b c).fun_sub (htr.fun_mul (hg b c))).div_const

/-! ## Section 3: Polynomial double primitive FTC and algebraic evaluation -/

private theorem t55c_eval_smul (y : MPt) (c : ℂ) (p : D5Poly) :
    MvPolynomial.eval y (c • p) = c * MvPolynomial.eval y p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private theorem t55c_continuous_eval (q : D5Poly) :
    Continuous (fun y : MPt => MvPolynomial.eval y q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : MPt => c)
  | add p₁ p₂ hp₁ hp₂ =>
    rw [show (fun y : MPt => MvPolynomial.eval y (p₁ + p₂)) =
        fun y => MvPolynomial.eval y p₁ + MvPolynomial.eval y p₂ from
      funext fun y => map_add _ _ _]
    exact hp₁.add hp₂
  | mul_X p a hp =>
    rw [show (fun y : MPt => MvPolynomial.eval y (p * MvPolynomial.X a)) =
        fun y => MvPolynomial.eval y p * y a from
      funext fun y => by rw [map_mul, MvPolynomial.eval_X]]
    exact hp.mul (continuous_apply a)

private theorem t55c_slice_monomial (a : Index) (e : Index →₀ ℕ) (c : ℂ) :
    wSliceI a (MvPolynomial.monomial e c) =
    MvPolynomial.monomial (e + Finsupp.single a 1) ((((e a : ℂ) + 1)⁻¹) * c) := by
  change Finsupp.lsum ℂ _ (Finsupp.single e c) = _
  rw [Finsupp.lsum_single, LinearMap.smul_apply, ← map_smul]
  rfl

private theorem t55c_slice2_factor (a : Index) (p : D5Poly) :
    ∃ q : D5Poly, wSliceI a (wSliceI a p) = MvPolynomial.X a * (MvPolynomial.X a * q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    let c' : ℂ := ((((e a + 1 : ℕ) : ℂ) + 1)⁻¹) * ((((e a : ℂ) + 1)⁻¹) * c)
    refine ⟨MvPolynomial.monomial e c', ?_⟩
    rw [t55c_slice_monomial, t55c_slice_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial]
    congr 1
    · rw [add_comm (Finsupp.single a 1) e, add_comm (Finsupp.single a 1) (e + Finsupp.single a 1)]
    · simp only [c', Finsupp.add_apply, Finsupp.single_eq_same]; ring
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨q₁, hq₁⟩ := hp₁
    obtain ⟨q₂, hq₂⟩ := hp₂
    refine ⟨q₁ + q₂, ?_⟩
    rw [map_add, map_add, hq₁, hq₂]
    ring

private theorem t55c_wRayI2_vanish_on_pivot (a : Index) (k : Index → ℂ) (q : D5Poly)
    (y : MPt) (hy : y a = 0) :
    MvPolynomial.eval y (wRayI2 a k q) = 0 ∧
    MvPolynomial.eval y (wRayD k (wRayI2 a k q)) = 0 := by
  obtain ⟨r, hr⟩ := t55c_slice2_factor a (wShear a k q)
  have hfac : wRayI2 a k q = MvPolynomial.X a * (MvPolynomial.X a * wShear a (-k) r) := by
    unfold wRayI2
    rw [hr, map_mul, map_mul]
    have hXa : wShear a (-k) (MvPolynomial.X a) = MvPolynomial.X a := by
      simp [wShear]
    rw [hXa]
  rw [hfac]
  constructor
  · simp [map_mul, MvPolynomial.eval_X, hy]
  · simp [Derivation.leibniz, map_add, map_mul, MvPolynomial.eval_X, hy]

private theorem t55c_poly_ftc_of_double_primitive
    [TrialClassHyp T_5_double_primitive] [TrialClassHyp T_5_trial_ray_derivative]
    (a : Index) (k : Index → ℂ) (hk : k a = 1) (n : ℕ) (q : D5Poly) (hq : q ∈ d5Hom n)
    (y : MPt) (hy : y a = 0) (τ : ℂ) :
    let u := wRayI2 a k q
    MvPolynomial.eval (wHitPoint y k τ) u =
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * τ ^ 2 * MvPolynomial.eval (wHitPoint y k ((s : ℂ) * τ)) q ∧
    MvPolynomial.eval (wHitPoint y k τ) (wRayD k u) =
      ∫ s in (0 : ℝ)..1, τ * MvPolynomial.eval (wHitPoint y k ((s : ℂ) * τ)) q := by
  intro u
  have hD2 : wRayD k (wRayD k u) = q := (t55c_hDoublePrim n a k hk).1 q hq |>.2
  obtain ⟨hu0, hdu0⟩ := t55c_wRayI2_vanish_on_pivot a k q y hy
  let f : ℂ → ℂ := fun t => MvPolynomial.eval (wHitPoint y k t) u
  let df : ℂ → ℂ := fun t => MvPolynomial.eval (wHitPoint y k t) (wRayD k u)
  let d2f : ℂ → ℂ := fun t => MvPolynomial.eval (wHitPoint y k t) q
  have hf0 : f 0 = 0 := by
    have h0 : wHitPoint y k 0 = y := funext fun b => by simp [wHitPoint]
    simpa only [f, h0] using hu0
  have hdf0 : df 0 = 0 := by
    have h0 : wHitPoint y k 0 = y := funext fun b => by simp [wHitPoint]
    simpa only [df, h0] using hdu0
  have hderiv_comp : ∀ (g g' : ℂ → ℂ), (∀ t : ℂ, HasDerivAt g (g' t) t) →
      ∀ s : ℝ, HasDerivAt (fun r : ℝ => g ((r : ℂ) * τ)) (τ * g' ((s : ℂ) * τ)) s := by
    intro g g' hg s
    have hmul : HasDerivAt (fun w : ℂ => w * τ) τ (s : ℂ) := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (s : ℂ)).mul_const τ
    have h2 := (hg ((s : ℂ) * τ)).scomp_of_eq (s : ℂ) hmul rfl
    have h3 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by
      simpa using (hasDerivAt_id' s).ofReal_comp
    have h4 := h2.scomp_of_eq s h3 rfl
    rw [smul_eq_mul, smul_eq_mul, one_mul] at h4
    exact h4
  have hfd : ∀ t : ℂ, HasDerivAt f (df t) t := fun t => t55c_hRayDeriv u k y t
  have hdf_d : ∀ t : ℂ, HasDerivAt df (d2f t) t := fun t => by
    simpa only [df, d2f, hD2] using t55c_hRayDeriv (wRayD k u) k y t
  have hd2_cont : Continuous (fun s : ℝ => d2f ((s : ℂ) * τ)) := by
    have h1 : Continuous (fun s : ℝ => wHitPoint y k ((s : ℂ) * τ)) :=
      continuous_pi fun b => continuous_const.add
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
    exact (t55c_continuous_eval q).comp h1
  constructor
  · have hg2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => f ((r : ℂ) * τ) + (1 - (r : ℂ)) * τ * df ((r : ℂ) * τ))
          ((1 - (s : ℂ)) * τ ^ 2 * d2f ((s : ℂ) * τ)) s := fun s _ => by
      have hf_s := hderiv_comp f df hfd s
      have hdf_s := hderiv_comp df d2f hdf_d s
      have h3 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by
        simpa using (hasDerivAt_id' s).ofReal_comp
      have hcoef : HasDerivAt (fun r : ℝ => (1 - (r : ℂ)) * τ) (-τ) s := by
        simpa only [neg_mul, one_mul] using (h3.const_sub (1 : ℂ)).mul_const τ
      have hsum := hf_s.add (hcoef.mul hdf_s)
      have halg : τ * df ((s : ℂ) * τ) + (-τ * df ((s : ℂ) * τ) +
          (1 - (s : ℂ)) * τ * (τ * d2f ((s : ℂ) * τ))) =
          (1 - (s : ℂ)) * τ ^ 2 * d2f ((s : ℂ) * τ) := by ring
      rwa [halg] at hsum
    have hint2 : IntervalIntegrable (fun s : ℝ => (1 - (s : ℂ)) * τ ^ 2 * d2f ((s : ℂ) * τ))
        MeasureTheory.volume 0 1 :=
      (((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).mul
        hd2_cont).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg2 hint2
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_self,
      add_zero, sub_zero, hf0, hdf0, mul_zero] at hftc
    exact hftc.symm
  · have hg1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => df ((r : ℂ) * τ)) (τ * d2f ((s : ℂ) * τ)) s :=
      fun s _ => hderiv_comp df d2f hdf_d s
    have hint1 : IntervalIntegrable (fun s : ℝ => τ * d2f ((s : ℂ) * τ))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul hd2_cont).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg1 hint1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, hdf0, sub_zero] at hftc
    exact hftc.symm

private theorem t55c_poly_affine_of_rayD2_zero
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1] [TrialClassHyp T_5_trial_ray_derivative]
    (f : D5Poly) (k y : MPt) (τ : ℂ) (hf : wRayD k (wRayD k f) = 0) :
    MvPolynomial.eval (wHitPoint y k τ) f =
      MvPolynomial.eval y f + τ * MvPolynomial.eval y (wRayD k f) := by
  let ρ : ℝ := ‖τ‖ + 1
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg τ) zero_lt_one
  have hτ_mem : τ ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; exact lt_add_one ‖τ‖
  let g1 : ℂ → ℂ := fun t => MvPolynomial.eval (wHitPoint y k t) (wRayD k f)
  have hg1_d : ∀ t : ℂ, HasDerivAt g1 0 t := fun t => by
    have h := t55c_hRayDeriv (wRayD k f) k y t
    simpa only [g1, hf, map_zero] using h
  have hg1_const : ∀ t ∈ ball (0 : ℂ) ρ, g1 t = g1 0 :=
    t55c_hJC.2.1.2.2.2.2.1 hρ (fun t _ => (hg1_d t).differentiableAt)
      (fun t _ => (hg1_d t).deriv)
  have hg1_0 : g1 0 = MvPolynomial.eval y (wRayD k f) := by
    have h0 : wHitPoint y k 0 = y := funext fun b => by simp [wHitPoint]
    simp only [g1, h0]
  let g2 : ℂ → ℂ := fun t =>
    MvPolynomial.eval (wHitPoint y k t) f - MvPolynomial.eval y f -
      t * MvPolynomial.eval y (wRayD k f)
  have hg2_d : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt g2 0 t := fun t ht => by
    have h1 : HasDerivAt g2 (g1 t - 1 * MvPolynomial.eval y (wRayD k f)) t :=
      ((t55c_hRayDeriv f k y t).sub_const (MvPolynomial.eval y f)).sub
        ((hasDerivAt_id t).mul_const (MvPolynomial.eval y (wRayD k f)))
    have hv : g1 t - 1 * MvPolynomial.eval y (wRayD k f) = 0 := by
      rw [hg1_const t ht, hg1_0]; ring
    rwa [hv] at h1
  have hg2_τ : g2 τ = g2 0 :=
    t55c_hJC.2.1.2.2.2.2.1 hρ (fun t ht => (hg2_d t ht).differentiableAt)
      (fun t ht => (hg2_d t ht).deriv) τ hτ_mem
  have hg2_0 : g2 0 = 0 := by
    have h0 : wHitPoint y k 0 = y := funext fun b => by simp [wHitPoint]
    simp [g2, h0]
  rw [hg2_0] at hg2_τ
  exact eq_of_sub_eq_zero (by linear_combination hg2_τ)

private theorem t55c_wRayD_smul (c : ℂ) (k : Index → ℂ) (p : D5Poly) :
    wRayD (c • k) p = c • wRayD k p := by
  change (∑ i : Index, (c * k i) • MvPolynomial.pderiv i p) =
    c • ∑ i : Index, k i • MvPolynomial.pderiv i p
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (smul_smul c (k i) _).symm

private theorem t55c_wTensorValue_mem_d5Hom {n : ℕ} (A : d5SymTF n) (k : Index → ℂ) :
    wTensorValue A.1 k ∈ d5Hom n := by
  unfold wTensorValue
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ ?_
  have hmem := A.2
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap] at hmem
  exact hmem.1.1 a b

/-! ## Section 4: Core non-circular Čech cochain identification (Clause 1) -/

private theorem t55c_rawMetric_an_and_det
    {N : ℕ} {trial_d : GenerationStage (N + 1)} {r_pt r_dir ρ₀ : ℝ}
    {d_trial : ℂ → MPt → ℂ} {T_read : SourceStageReadout}
    (hd0 : ∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1)
    (hCan : FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read) :
    (∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => T_read.lift.rawMetric q.1 q.2 a b) (0, y)) ∧
    (∀ y ∈ ball (0 : MPt) r_pt, (T_read.lift.rawMetric 0 y).det ≠ 0) := by
  refine ⟨fun y hy a b =>
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 y (by rw [hCan.1]; exact hy)).2 a b,
    fun y hy => ?_⟩
  have hAdet : (T_read.lift.auxMetric 0 y).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
  have hAeq : T_read.lift.auxMetric 0 y = T_read.lift.rawMetric 0 y := by
    rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
    unfold ft5RawOfAux
    rw [hd0 y hy]; simp
  rwa [← hAeq]

private theorem t55c_schouten_coeff_analyticOn
    [TrialClassHyp T_6_amp_coeff_spatial_deriv]
    (N : ℕ) (g_trial : ℂ → MetricField) {r_pt : ℝ}
    (hg_an : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => g_trial q.1 q.2 a b) (0, y))
    (hgdet : ∀ y ∈ ball (0 : MPt) r_pt, (g_trial 0 y).det ≠ 0) :
    (∀ y ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => generationTraceFreeSchouten (g_trial q.1) q.2 b c) (0, y)) ∧
    (∀ b c : Index,
      AnalyticOnNhd ℂ (fun y : MPt =>
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) y b c) (N + 1))
        (ball (0 : MPt) r_pt)) := by
  have hP_joint : ∀ y ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => generationTraceFreeSchouten (g_trial q.1) q.2 b c) (0, y) :=
    fun y hy b c => t55c_schouten_joint_analyticAt g_trial y (hg_an y hy) (hgdet y hy) b c
  refine ⟨hP_joint, fun b c y hy => ?_⟩
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 (hP_joint y hy b c).eventually_analyticAt
  have hprod : AnalyticOnNhd ℂ (fun q : ℂ × MPt =>
      generationTraceFreeSchouten (g_trial q.1) q.2 b c) (ball (0 : ℂ) δ' ×ˢ ball y δ') :=
    fun q hq => hball (show q ∈ ball ((0 : ℂ), y) δ' by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hq.1, hq.2⟩)
  exact (t55c_hAmpSD MPt (ball y δ') δ'
    (fun q => generationTraceFreeSchouten (g_trial q.1) q.2 b c) isOpen_ball hδ' hprod).1
    (N + 1) y (mem_ball_self hδ')

private theorem t55c_defect_scalar_integral_eq
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {N : ℕ} (trial_d : GenerationStage (N + 1)) {r_pt R δ : ℝ}
    (d_trial : ℂ → MPt → ℂ) (T_strict : SourceStageReadout) (g_trial : ℂ → MetricField)
    (hrpt : 0 < r_pt)
    (hd0 : ∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1)
    (hFin : IsFiniteContactStage trial_d) (hR : 1 < R) (hδ : 0 < δ)
    (htube : ∀ c : K5Chart, k5Tube δ R ⊆ trial_d.chart c)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t)
    (P_top : MPt → ℂ) (hPtop_anOn : AnalyticOnNhd ℂ P_top (ball (0 : MPt) r_pt))
    (hPtop_def : ∀ y : MPt, P_top y =
      ∑ b : Index, ∑ c : Index,
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) y b c) (N + 1) *
          wNullFrame t (p1p1Coord s t p) b * wNullFrame t (p1p1Coord s t p) c)
    (hODE_st : ∀ z ∈ trial_d.overlap (trialK5Chart t) (trialK5Chart s),
      let i := trialK5Chart t
      let j := trialK5Chart s
      let τ₀ : ℂ := ft2HitTime i j z
      let v₀ : MPt := ft2RayDir i z
      let Q_i : ℂ → ℂ := fun w =>
        d_trial 0 (ft2RayPoint i z w) *
          ∑ b : Index, ∑ c : Index,
            ampTaylorCoeff
              (fun ε => generationTraceFreeSchouten (g_trial ε) (ft2RayPoint i z w) b c)
              (N + 1) * v₀ b * v₀ c
      trialActualDefectAtOrder N T_strict i j z 0 =
        ∫ u in (0 : ℝ)..1, (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀) ∧
      trialActualDefectAtOrder N T_strict i j z 1 =
        k5Multiplier i j z * ∫ u in (0 : ℝ)..1, τ₀ * Q_i ((u : ℂ) * τ₀)) :
    let p_t := p1p1Coord s t p
    let k_t := wNullFrame t p_t
    let k_s := wNullFrame s p
    let μ := p1p1Mult 1 1 s t p
    let Y_i : MPt → MPt := fun x => x - x (wPivot t) • k_t
    let T_w : MPt → ℂ := fun x => (x - x (wPivot s) • k_s) (wPivot t)
    let Φ : MPt → ℝ → ℂ := fun x u =>
      ((1 - (u : ℂ)) * T_w x ^ 2 + x (wPivot s) * μ * T_w x) *
        P_top (wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x))
    (trialActualDefectScalar N T_strict s t p =ᶠ[𝓝 (0 : MPt)]
      fun x : MPt => ∫ u in (0 : ℝ)..1, Φ x u) ∧
    AnalyticAt ℂ (trialActualDefectScalar N T_strict s t p) 0 := by
  intro p_t k_t k_s μ Y_i T_w Φ
  obtain ⟨-, -, h1, h2, -⟩ := t55c_hOverlap R s t p hR hp
  let i := trialK5Chart t
  let j := trialK5Chart s
  let Y_j : MPt → MPt := fun x => x - x (wPivot s) • k_s
  let γ : MPt → ℝ → MPt := fun x u => wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x)
  have hYi_cont : Continuous Y_i := continuous_id.sub ((continuous_apply _).smul continuous_const)
  have hTw_cont : Continuous T_w :=
    (continuous_apply _).comp (continuous_id.sub ((continuous_apply _).smul continuous_const))
  have hγ_cont : Continuous (fun q : MPt × ℝ => γ q.1 q.2) :=
    continuous_pi fun a =>
      ((continuous_apply a).comp (hYi_cont.comp continuous_fst)).add
        (((Complex.continuous_ofReal.comp continuous_snd).mul (hTw_cont.comp continuous_fst)).mul
          continuous_const)
  have hz0_in : trialFlatSkyPoint t p_t 0 ∈ trial_d.overlap i j :=
    t55c_skyPoint_zero_mem_overlap trial_d hFin hR hδ htube s t hp
  have hov_nhds : ∀ᶠ x in 𝓝 (0 : MPt), trialFlatSkyPoint t p_t x ∈ trial_d.overlap i j :=
    (t55c_trialFlatSkyPoint_continuous t p_t).continuousAt.eventually
      ((hFin.2.1 i j).1.mem_nhds hz0_in)
  obtain ⟨r_ov, hr_ov, hball_ov⟩ := Metric.mem_nhds_iff.1 hov_nhds
  let C : ℝ := 1 + ‖k_t‖ + (1 + ‖k_s‖) * ‖k_t‖ + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
        (mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)))
      zero_lt_one
  let r_γ : ℝ := r_pt / C
  have hr_γ : 0 < r_γ := div_pos hrpt hC
  have hball_γ : ∀ x ∈ ball (0 : MPt) r_γ, ∀ u ∈ Set.Icc (0 : ℝ) 1, γ x u ∈ ball (0 : MPt) r_pt := by
    intro x hx u hu
    rw [mem_ball_zero_iff] at hx ⊢
    have hYi_le : ‖Y_i x‖ ≤ (1 + ‖k_t‖) * ‖x‖ := by
      have hx1 : ‖x (wPivot t)‖ ≤ ‖x‖ := norm_le_pi_norm x (wPivot t)
      calc ‖x - x (wPivot t) • k_t‖
          ≤ ‖x‖ + ‖x (wPivot t) • k_t‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x (wPivot t)‖ * ‖k_t‖ := by rw [norm_smul]
        _ ≤ ‖x‖ + ‖x‖ * ‖k_t‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
        _ = (1 + ‖k_t‖) * ‖x‖ := by ring
    have hYj_le : ‖Y_j x‖ ≤ (1 + ‖k_s‖) * ‖x‖ := by
      have hx1 : ‖x (wPivot s)‖ ≤ ‖x‖ := norm_le_pi_norm x (wPivot s)
      calc ‖x - x (wPivot s) • k_s‖
          ≤ ‖x‖ + ‖x (wPivot s) • k_s‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x (wPivot s)‖ * ‖k_s‖ := by rw [norm_smul]
        _ ≤ ‖x‖ + ‖x‖ * ‖k_s‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
        _ = (1 + ‖k_s‖) * ‖x‖ := by ring
    have hTw_le : ‖T_w x‖ ≤ (1 + ‖k_s‖) * ‖x‖ := (norm_le_pi_norm (Y_j x) (wPivot t)).trans hYj_le
    have hu_le : ‖(u : ℂ) * T_w x‖ ≤ (1 + ‖k_s‖) * ‖x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      calc u * ‖T_w x‖ ≤ 1 * ‖T_w x‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
        _ = ‖T_w x‖ := one_mul _
        _ ≤ (1 + ‖k_s‖) * ‖x‖ := hTw_le
    have hγ_le : ‖γ x u‖ ≤ (1 + ‖k_t‖ + (1 + ‖k_s‖) * ‖k_t‖) * ‖x‖ := by
      change ‖Y_i x + ((u : ℂ) * T_w x) • k_t‖ ≤ _
      calc ‖Y_i x + ((u : ℂ) * T_w x) • k_t‖
          ≤ ‖Y_i x‖ + ‖((u : ℂ) * T_w x) • k_t‖ := norm_add_le _ _
        _ = ‖Y_i x‖ + ‖(u : ℂ) * T_w x‖ * ‖k_t‖ := by rw [norm_smul]
        _ ≤ (1 + ‖k_t‖) * ‖x‖ + ((1 + ‖k_s‖) * ‖x‖) * ‖k_t‖ :=
            add_le_add hYi_le (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))
        _ = (1 + ‖k_t‖ + (1 + ‖k_s‖) * ‖k_t‖) * ‖x‖ := by ring
    have hCle : 1 + ‖k_t‖ + (1 + ‖k_s‖) * ‖k_t‖ ≤ C := le_add_of_nonneg_right zero_le_one
    calc ‖γ x u‖ ≤ (1 + ‖k_t‖ + (1 + ‖k_s‖) * ‖k_t‖) * ‖x‖ := hγ_le
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hCle (norm_nonneg _)
      _ < C * (r_pt / C) := mul_lt_mul_of_pos_left hx hC
      _ = r_pt := mul_div_cancel₀ r_pt hC.ne'
  let r₁ : ℝ := min r_ov r_γ
  have hr₁ : 0 < r₁ := lt_min hr_ov hr_γ
  have hball_ov₁ : ∀ x ∈ ball (0 : MPt) r₁, trialFlatSkyPoint t p_t x ∈ trial_d.overlap i j :=
    fun x hx => hball_ov (ball_subset_ball (min_le_left _ _) hx)
  have hball_γ₁ : ∀ x ∈ ball (0 : MPt) r₁, ∀ u ∈ Set.Icc (0 : ℝ) 1, γ x u ∈ ball (0 : MPt) r_pt :=
    fun x hx => hball_γ x (ball_subset_ball (min_le_right _ _) hx)
  have hScalar_eq : ∀ x ∈ ball (0 : MPt) r₁,
      trialActualDefectScalar N T_strict s t p x = ∫ u in (0 : ℝ)..1, Φ x u := by
    intro x hx
    obtain ⟨hhit, -, -, -, -, hray⟩ := t55c_hitTime_and_ray_eq s t p x h1 h2
    obtain ⟨hd_0, hd_1⟩ := hODE_st (trialFlatSkyPoint t p_t x) (hball_ov₁ x hx)
    have hQ_eq : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        d_trial 0 (ft2RayPoint i (trialFlatSkyPoint t p_t x)
            ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) *
          (∑ b : Index, ∑ c : Index,
            ampTaylorCoeff
              (fun ε => generationTraceFreeSchouten (g_trial ε)
                (ft2RayPoint i (trialFlatSkyPoint t p_t x)
                  ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) b c) (N + 1) *
              ft2RayDir i (trialFlatSkyPoint t p_t x) b *
              ft2RayDir i (trialFlatSkyPoint t p_t x) c) = P_top (γ x u) := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hrp : ft2RayPoint i (trialFlatSkyPoint t p_t x)
          ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x)) = γ x u := hray (u : ℂ)
      rw [hrp, hd0 (γ x u) (hball_γ₁ x hx u hu), one_mul, hPtop_def]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [t55c_rayDir_eq t p_t x]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsq : ft2Sign i * ft2Sign i = 1 := t55c_ft2Sign_sq i
      calc _ = ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (γ x u) b c)
              (N + 1) * k_t b * k_t c * (ft2Sign i * ft2Sign i) := by ring
        _ = _ := by rw [hsq, mul_one]
    have hP_cont : ContinuousOn (fun u : ℝ => P_top (γ x u)) (Set.uIcc 0 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hA := hPtop_anOn (γ x u) (hball_γ₁ x hx u hu)
      have hcu : ContinuousAt (fun r : ℝ => γ x r) u :=
        (hγ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      exact (hA.continuousAt.comp hcu).continuousWithinAt
    have hI0 : trialActualDefectAtOrder N T_strict i j (trialFlatSkyPoint t p_t x) 0 =
        ∫ u in (0 : ℝ)..1, (1 - (u : ℂ)) * T_w x ^ 2 * P_top (γ x u) := by
      rw [hd_0]
      refine intervalIntegral.integral_congr fun u hu => ?_
      dsimp only
      change (1 - (u : ℂ)) * ft2HitTime i j (trialFlatSkyPoint t p_t x) ^ 2 *
          (d_trial 0 (ft2RayPoint i (trialFlatSkyPoint t p_t x)
              ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) *
            (∑ b : Index, ∑ c : Index,
              ampTaylorCoeff
                (fun ε => generationTraceFreeSchouten (g_trial ε)
                  (ft2RayPoint i (trialFlatSkyPoint t p_t x)
                    ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) b c) (N + 1) *
                ft2RayDir i (trialFlatSkyPoint t p_t x) b *
                ft2RayDir i (trialFlatSkyPoint t p_t x) c)) = _
      rw [hQ_eq u hu, hhit]
      have hsq : ft2Sign i * ft2Sign i = 1 := t55c_ft2Sign_sq i
      calc (1 - (u : ℂ)) * (ft2Sign i * T_w x) ^ 2 * P_top (γ x u)
          = (1 - (u : ℂ)) * (ft2Sign i * ft2Sign i) * T_w x ^ 2 * P_top (γ x u) := by ring
        _ = (1 - (u : ℂ)) * T_w x ^ 2 * P_top (γ x u) := by rw [hsq, mul_one]
    have hI1 : (ft2Sign j * x (wPivot s)) *
          trialActualDefectAtOrder N T_strict i j (trialFlatSkyPoint t p_t x) 1 =
        ∫ u in (0 : ℝ)..1, x (wPivot s) * μ * T_w x * P_top (γ x u) := by
      rw [hd_1, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      dsimp only
      change (ft2Sign j * x (wPivot s) * k5Multiplier i j (trialFlatSkyPoint t p_t x)) *
          (ft2HitTime i j (trialFlatSkyPoint t p_t x) *
            (d_trial 0 (ft2RayPoint i (trialFlatSkyPoint t p_t x)
                ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) *
              (∑ b : Index, ∑ c : Index,
                ampTaylorCoeff
                  (fun ε => generationTraceFreeSchouten (g_trial ε)
                    (ft2RayPoint i (trialFlatSkyPoint t p_t x)
                      ((u : ℂ) * ft2HitTime i j (trialFlatSkyPoint t p_t x))) b c) (N + 1) *
                  ft2RayDir i (trialFlatSkyPoint t p_t x) b *
                  ft2RayDir i (trialFlatSkyPoint t p_t x) c))) = _
      rw [hQ_eq u hu, hhit, t55c_k5Multiplier_eq s t p x h1 h2]
      have hsq_i : ft2Sign i * ft2Sign i = 1 := t55c_ft2Sign_sq i
      have hsq_j : ft2Sign j * ft2Sign j = 1 := t55c_ft2Sign_sq j
      calc (ft2Sign j * x (wPivot s) * (ft2Sign i * ft2Sign j * μ)) *
            (ft2Sign i * T_w x * P_top (γ x u))
          = (ft2Sign i * ft2Sign i) * (ft2Sign j * ft2Sign j) *
            (x (wPivot s) * μ * T_w x * P_top (γ x u)) := by ring
        _ = x (wPivot s) * μ * T_w x * P_top (γ x u) := by rw [hsq_i, hsq_j, one_mul, one_mul]
    have hint0 : IntervalIntegrable (fun u : ℝ => (1 - (u : ℂ)) * T_w x ^ 2 * P_top (γ x u))
        MeasureTheory.volume 0 1 :=
      (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
        continuousOn_const).mul hP_cont).intervalIntegrable
    have hint1 : IntervalIntegrable (fun u : ℝ => x (wPivot s) * μ * T_w x * P_top (γ x u))
        MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul hP_cont).intervalIntegrable
    unfold trialActualDefectScalar
    dsimp only
    rw [hI0, hI1, ← intervalIntegral.integral_add hint0 hint1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [Φ, γ]; ring
  have hΦ_cont : ContinuousOn (fun q : MPt × ℝ => Φ q.1 q.2) (ball (0 : MPt) r₁ ×ˢ Set.Icc 0 1) := by
    intro q hq
    have hP_c : ContinuousWithinAt (fun v : MPt × ℝ => P_top (γ v.1 v.2))
        (ball (0 : MPt) r₁ ×ˢ Set.Icc 0 1) q :=
      (ContinuousAt.comp (g := P_top) (f := fun v : MPt × ℝ => γ v.1 v.2)
        (hPtop_anOn (γ q.1 q.2) (hball_γ₁ q.1 hq.1 q.2 hq.2)).continuousAt
        hγ_cont.continuousAt).continuousWithinAt
    have hcoef_c : Continuous (fun v : MPt × ℝ =>
        (1 - (v.2 : ℂ)) * T_w v.1 ^ 2 + v.1 (wPivot s) * μ * T_w v.1) :=
      (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
        ((hTw_cont.comp continuous_fst).pow 2)).add
        ((((continuous_apply _).comp continuous_fst).mul continuous_const).mul
          (hTw_cont.comp continuous_fst)))
    exact hcoef_c.continuousWithinAt.mul hP_c
  have hΦ_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun x : MPt => Φ x u) (ball (0 : MPt) r₁) := by
    intro u hu x hx
    let pr : Index → (MPt →L[ℂ] ℂ) := fun a =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a
    have hYi_d : DifferentiableAt ℂ Y_i x :=
      differentiableAt_id.sub ((pr (wPivot t)).differentiableAt.smul_const k_t)
    have hTw_d : DifferentiableAt ℂ T_w x :=
      (pr (wPivot t)).differentiableAt.comp x
        (differentiableAt_id.sub ((pr (wPivot s)).differentiableAt.smul_const k_s))
    have hγ_d : DifferentiableAt ℂ (fun y : MPt => γ y u) x :=
      differentiableAt_pi.mpr fun a =>
        ((pr a).differentiableAt.comp x hYi_d).add
          (((differentiableAt_const (u : ℂ)).mul hTw_d).mul (differentiableAt_const (k_t a)))
    have hP_d : DifferentiableAt ℂ (fun y : MPt => P_top (γ y u)) x :=
      (hPtop_anOn (γ x u) (hball_γ₁ x hx u hu)).differentiableAt.comp x hγ_d
    have hcoef_d : DifferentiableAt ℂ (fun y : MPt =>
        (1 - (u : ℂ)) * T_w y ^ 2 + y (wPivot s) * μ * T_w y) x :=
      ((differentiableAt_const _).mul (hTw_d.pow 2)).add
        ((((pr (wPivot s)).differentiableAt).mul (differentiableAt_const μ)).mul hTw_d)
    exact (hcoef_d.mul hP_d).differentiableWithinAt
  have hFint_an : AnalyticAt ℂ (fun x : MPt => ∫ u in (0 : ℝ)..1, Φ x u) 0 :=
    t55c_hOsgood MPt (ball (0 : MPt) r₁) _ isOpen_ball
      (t55c_hIntFDeriv MPt (ball (0 : MPt) r₁) Φ 0 1 isOpen_ball zero_le_one hΦ_cont hΦ_diff).1
      0 (mem_ball_self hr₁)
  have hScalar_ev : trialActualDefectScalar N T_strict s t p =ᶠ[𝓝 (0 : MPt)]
      fun x : MPt => ∫ u in (0 : ℝ)..1, Φ x u :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₁)) hScalar_eq
  exact ⟨hScalar_ev, hFint_an.congr hScalar_ev.symm⟩

private theorem t55c_defect_cochain_eval_eq_integral
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    (N n : ℕ) (T_strict : SourceStageReadout) (s t : P1P1Chart) (p : ℂ × ℂ)
    {r_pt : ℝ} (hrpt : 0 < r_pt)
    (P_top : MPt → ℂ) (hPtop_anOn : AnalyticOnNhd ℂ P_top (ball (0 : MPt) r_pt))
    (hScalar_ev :
      let k_t := wNullFrame t (p1p1Coord s t p)
      let k_s := wNullFrame s p
      let μ := p1p1Mult 1 1 s t p
      let Y_i : MPt → MPt := fun x => x - x (wPivot t) • k_t
      let T_w : MPt → ℂ := fun x => (x - x (wPivot s) • k_s) (wPivot t)
      trialActualDefectScalar N T_strict s t p =ᶠ[𝓝 (0 : MPt)] fun x : MPt =>
        ∫ u in (0 : ℝ)..1,
          ((1 - (u : ℂ)) * T_w x ^ 2 + x (wPivot s) * μ * T_w x) *
            P_top (wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x)))
    (hScalar_an : AnalyticAt ℂ (trialActualDefectScalar N T_strict s t p) 0)
    (x : MPt) :
    let k_t := wNullFrame t (p1p1Coord s t p)
    let k_s := wNullFrame s p
    let μ := p1p1Mult 1 1 s t p
    let Y_i : MPt → MPt := fun y => y - y (wPivot t) • k_t
    let T_w : MPt → ℂ := fun y => (y - y (wPivot s) • k_s) (wPivot t)
    MvPolynomial.eval x (trialActualDefectCochain N T_strict (n + 2) s t p) =
      ∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) * T_w x ^ 2 + x (wPivot s) * μ * T_w x) *
          ampTaylorCoeff (fun lam : ℂ => P_top (lam • wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x))) n := by
  intro k_t k_s μ Y_i T_w
  let Φ : MPt → ℝ → ℂ := fun y u =>
    ((1 - (u : ℂ)) * T_w y ^ 2 + y (wPivot s) * μ * T_w y) *
      P_top (wHitPoint (Y_i y) k_t ((u : ℂ) * T_w y))
  have hLHS_rad : MvPolynomial.eval x (trialActualDefectCochain N T_strict (n + 2) s t p) =
      ampTaylorCoeff (fun lam : ℂ => ∫ u in (0 : ℝ)..1, Φ (lam • x) u) (n + 2) := by
    unfold trialActualDefectCochain trialSpatialHomogeneous
    rw [dite_eq_left hScalar_an, t55c_hRadial _ hScalar_an (n + 2) x]
    have hrad_ev : (fun lam : ℂ => trialActualDefectScalar N T_strict s t p (lam • x)) =ᶠ[𝓝 (0 : ℂ)]
        fun lam : ℂ => ∫ u in (0 : ℝ)..1, Φ (lam • x) u := by
      have hcont : ContinuousAt (fun lam : ℂ => lam • x) 0 := continuousAt_id.smul continuousAt_const
      have hScalar_ev0 : trialActualDefectScalar N T_strict s t p =ᶠ[𝓝 ((0 : ℂ) • x)]
          fun y : MPt => ∫ u in (0 : ℝ)..1, Φ y u := by
        rw [zero_smul]; exact hScalar_ev
      exact hcont.eventually hScalar_ev0
    exact (t55c_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 2) _ _).1
      (t55c_hJC.1.2.1 (n + 2) hrad_ev) (n + 2) le_rfl
  have hYi_smul : ∀ lam : ℂ, Y_i (lam • x) = lam • Y_i x := fun lam => funext fun a => by
    simp only [Y_i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hTw_smul : ∀ lam : ℂ, T_w (lam • x) = lam * T_w x := fun lam => by
    simp only [T_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hγ_smul : ∀ (lam : ℂ) (u : ℝ),
      wHitPoint (Y_i (lam • x)) k_t ((u : ℂ) * T_w (lam • x)) =
        lam • wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x) := fun lam u => funext fun a => by
    simp only [wHitPoint, hYi_smul, hTw_smul, Pi.smul_apply, smul_eq_mul]; ring
  let c_x : ℝ → ℂ := fun u => (1 - (u : ℂ)) * T_w x ^ 2 + x (wPivot s) * μ * T_w x
  have hcx_cont : ContinuousOn c_x (Set.Icc 0 1) :=
    (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul continuousOn_const).add
      continuousOn_const)
  let F_x : ℂ × ℂ → ℂ := fun q => P_top (q.2 • wHitPoint (Y_i x) k_t (q.1 * T_w x))
  have hFx_scale : ∀ (lam : ℂ) (u : ℝ), Φ (lam • x) u = lam ^ 2 * (c_x u * F_x ((u : ℂ), lam)) :=
    fun lam u => by
      dsimp only [Φ, c_x, F_x]
      rw [hγ_smul lam u, hTw_smul lam]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  let M_x : ℝ := ‖Y_i x‖ + ‖T_w x‖ * ‖k_t‖ + 1
  have hMx : 0 < M_x :=
    add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      zero_lt_one
  let r₂ : ℝ := r_pt / M_x
  have hr₂ : 0 < r₂ := div_pos hrpt hMx
  have hFx_an : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ ball (0 : ℂ) r₂, AnalyticAt ℂ F_x ((u : ℂ), lam) := by
    intro u hu lam hlam
    have hnorm_γ : ‖wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x)‖ < M_x := by
      have h1_eq : wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x) = Y_i x + ((u : ℂ) * T_w x) • k_t := rfl
      rw [h1_eq]
      have hle : ‖((u : ℂ) * T_w x) • k_t‖ ≤ ‖T_w x‖ * ‖k_t‖ := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        have h2 := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg (T_w x))
        rw [one_mul] at h2
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg k_t)
      calc ‖Y_i x + ((u : ℂ) * T_w x) • k_t‖
          ≤ ‖Y_i x‖ + ‖((u : ℂ) * T_w x) • k_t‖ := norm_add_le _ _
        _ ≤ ‖Y_i x‖ + ‖T_w x‖ * ‖k_t‖ := add_le_add le_rfl hle
        _ < M_x := lt_add_one _
    have hmem : lam • wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x) ∈ ball (0 : MPt) r_pt := by
      rw [mem_ball_zero_iff, norm_smul]
      have hlam_lt : ‖lam‖ < r_pt / M_x := mem_ball_zero_iff.1 hlam
      calc ‖lam‖ * ‖wHitPoint (Y_i x) k_t ((u : ℂ) * T_w x)‖
          ≤ ‖lam‖ * M_x := mul_le_mul_of_nonneg_left hnorm_γ.le (norm_nonneg lam)
        _ < (r_pt / M_x) * M_x := mul_lt_mul_of_pos_right hlam_lt hMx
        _ = r_pt := div_mul_cancel₀ r_pt hMx.ne'
    have hmapA : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 • wHitPoint (Y_i x) k_t (q.1 * T_w x)) ((u : ℂ), lam) :=
      analyticAt_snd.smul (AnalyticAt.pi fun a =>
        analyticAt_const.fun_add ((analyticAt_fst.fun_mul analyticAt_const).fun_mul analyticAt_const))
    exact AnalyticAt.comp (g := P_top)
      (f := fun q : ℂ × ℂ => q.2 • wHitPoint (Y_i x) k_t (q.1 * T_w x))
      (hPtop_anOn _ hmem) hmapA
  obtain ⟨hInt_an, hInt_coeff⟩ := t55c_ampTaylorCoeff_intervalIntegral hr₂ c_x hcx_cont F_x hFx_an n
  rw [hLHS_rad]
  have hpull : (fun lam : ℂ => ∫ u in (0 : ℝ)..1, Φ (lam • x) u) =
      fun lam : ℂ => lam ^ 2 * ∫ u in (0 : ℝ)..1, c_x u * F_x ((u : ℂ), lam) := funext fun lam => by
    simp_rw [hFx_scale, intervalIntegral.integral_const_mul]
  rw [hpull, t55c_ampTaylorCoeff_sq_mul hInt_an n, hInt_coeff]

private theorem t55c_Ptop_radial_taylor
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    {N n : ℕ} {r_pt : ℝ} (hrpt : 0 < r_pt)
    (g_trial : ℂ → MetricField) (A_m : d5SymTF n) (k_t : MPt)
    (hP_joint : ∀ y ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      AnalyticAt ℂ (fun q : ℂ × MPt => generationTraceFreeSchouten (g_trial q.1) q.2 b c) (0, y))
    (hPcoeff_anOn : ∀ b c : Index,
      AnalyticOnNhd ℂ (fun y : MPt =>
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) y b c) (N + 1))
        (ball (0 : MPt) r_pt))
    (hFT3_read : ft3TrialSchoutenReadout N g_trial (n + 2) A_m) (y : MPt) :
    ampTaylorCoeff (fun lam : ℂ =>
      ∑ b : Index, ∑ c : Index,
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1) *
          k_t b * k_t c) n =
      MvPolynomial.eval y (wTensorValue A_m.1 k_t) := by
  have hterm_an : ∀ b c : Index, AnalyticAt ℂ (fun lam : ℂ =>
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1)) 0 :=
    fun b c => AnalyticAt.comp
      (g := fun w => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) w b c) (N + 1))
      (f := fun lam : ℂ => lam • y)
      (by simpa only [zero_smul] using hPcoeff_anOn b c 0 (mem_ball_self hrpt))
      (analyticAt_id.smul analyticAt_const)
  rw [t55c_ampTaylorCoeff_sum Finset.univ
    (fun b lam => ∑ c : Index,
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1) *
        k_t b * k_t c)
    (fun b _ => Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      ((hterm_an b c).fun_mul analyticAt_const).fun_mul analyticAt_const) n]
  simp only [wTensorValue, map_sum, t55c_eval_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [t55c_ampTaylorCoeff_sum Finset.univ
    (fun c lam =>
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1) *
        k_t b * k_t c)
    (fun c _ => ((hterm_an b c).fun_mul analyticAt_const).fun_mul analyticAt_const) n]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : (fun lam : ℂ =>
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1) *
        k_t b * k_t c) =
      fun lam : ℂ => (k_t b * k_t c) *
        ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (lam • y) b c) (N + 1) :=
    funext fun _ => by ring
  rw [he, t55c_ampTaylorCoeff_const_mul]
  congr 1
  have hH_an : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      generationTraceFreeSchouten (g_trial q.1) (q.2 • y) b c) (0, 0) :=
    AnalyticAt.comp (g := fun q : ℂ × MPt => generationTraceFreeSchouten (g_trial q.1) q.2 b c)
      (f := fun q : ℂ × ℂ => (q.1, q.2 • y))
      (by simpa only [zero_smul] using hP_joint 0 (mem_ball_self hrpt) b c)
      (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))
  rw [t55c_ampTaylorCoeff_comm hH_an (N + 1) n]
  simpa only [Nat.add_sub_cancel] using (hFT3_read b c y).symm

private theorem t55c_wDelta_eval_eq_integral
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_weighted_realize_tensor]
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_5_double_primitive]
    [TrialClassHyp T_5_trial_ray_derivative]
    {R : ℝ} (hR : 1 < R) {n : ℕ} (A_m : d5SymTF n)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) (x : MPt) :
    let p_t := p1p1Coord s t p
    let k_t := wNullFrame t p_t
    let k_s := wNullFrame s p
    let μ := p1p1Mult 1 1 s t p
    let Y_i : MPt := x - x (wPivot t) • k_t
    let T_w : ℂ := (x - x (wPivot s) • k_s) (wPivot t)
    MvPolynomial.eval x (wDelta (wTrialPrimitive A_m.1) s t p) =
      ∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) * T_w ^ 2 + x (wPivot s) * μ * T_w) *
          MvPolynomial.eval (wHitPoint Y_i k_t ((u : ℂ) * T_w)) (wTensorValue A_m.1 k_t) := by
  intro p_t k_t k_s μ Y_i T_w
  obtain ⟨-, -, h1, h2, -⟩ := t55c_hOverlap R s t p hR hp
  let Y_j : MPt := x - x (wPivot s) • k_s
  obtain ⟨-, hyi0, hyj0, hhit_ij, hhit_jx, -⟩ := t55c_hitTime_and_ray_eq s t p x h1 h2
  let u_prim : WChart0 := wTrialPrimitive A_m.1
  have hZ1_prim : WKernelZ1 R (n + 2) (wDelta u_prim) :=
    (t55c_hRealize R n A_m.1 hR A_m.2).1
  have hD2_delta : wRayD k_s (wRayD k_s (wDelta u_prim s t p)) = 0 :=
    (hZ1_prim.2 s t p hp).2
  have hRHS_aff : MvPolynomial.eval x (wDelta u_prim s t p) =
      MvPolynomial.eval Y_j (wDelta u_prim s t p) +
        x (wPivot s) * MvPolynomial.eval Y_j (wRayD k_s (wDelta u_prim s t p)) := by
    have h1_eq := t55c_poly_affine_of_rayD2_zero (wDelta u_prim s t p) k_s Y_j (x (wPivot s)) hD2_delta
    rwa [hhit_jx] at h1_eq
  obtain ⟨hus0, hdus0⟩ := t55c_wRayI2_vanish_on_pivot (wPivot s) k_s (wTensorValue A_m.1 k_s) Y_j hyj0
  have hdel_val : MvPolynomial.eval Y_j (wDelta u_prim s t p) =
      MvPolynomial.eval (wHitPoint Y_i k_t T_w) (u_prim t p_t) := by
    rw [hhit_ij]
    change MvPolynomial.eval Y_j (u_prim t p_t - u_prim s p) = _
    rw [map_sub, show u_prim s p = wRayI2 (wPivot s) k_s (wTensorValue A_m.1 k_s) from rfl,
      hus0, sub_zero]
  have hdel_der : MvPolynomial.eval Y_j (wRayD k_s (wDelta u_prim s t p)) =
      μ * MvPolynomial.eval (wHitPoint Y_i k_t T_w) (wRayD k_t (u_prim t p_t)) := by
    rw [hhit_ij]
    change MvPolynomial.eval Y_j (wRayD k_s (u_prim t p_t - u_prim s p)) = _
    rw [map_sub, map_sub, show u_prim s p = wRayI2 (wPivot s) k_s (wTensorValue A_m.1 k_s) from rfl,
      hdus0, sub_zero, show k_s = μ • k_t from t55c_wNullFrame_transition s t p h1 h2,
      t55c_wRayD_smul, t55c_eval_smul]
  obtain ⟨hPftc0, hPftc1⟩ := t55c_poly_ftc_of_double_primitive (wPivot t) k_t
    (t55c_hRayTrans.1 t p_t) n (wTensorValue A_m.1 k_t) (t55c_wTensorValue_mem_d5Hom A_m k_t)
    Y_i hyi0 T_w
  have hPpoly_cont : Continuous (fun u : ℝ =>
      MvPolynomial.eval (wHitPoint Y_i k_t ((u : ℂ) * T_w)) (wTensorValue A_m.1 k_t)) :=
    (t55c_continuous_eval _).comp (continuous_pi fun a =>
      continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  have hint_a : IntervalIntegrable (fun u : ℝ =>
      (1 - (u : ℂ)) * T_w ^ 2 * MvPolynomial.eval (wHitPoint Y_i k_t ((u : ℂ) * T_w))
        (wTensorValue A_m.1 k_t))
      MeasureTheory.volume 0 1 :=
    (((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).mul
      hPpoly_cont).intervalIntegrable 0 1
  have hint_b : IntervalIntegrable (fun u : ℝ =>
      x (wPivot s) * μ * (T_w * MvPolynomial.eval (wHitPoint Y_i k_t ((u : ℂ) * T_w))
        (wTensorValue A_m.1 k_t)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_const.mul hPpoly_cont)).intervalIntegrable 0 1
  rw [hRHS_aff, hdel_val, hdel_der, ← mul_assoc]
  change MvPolynomial.eval (wHitPoint Y_i k_t T_w) (wRayI2 (wPivot t) k_t (wTensorValue A_m.1 k_t)) +
      x (wPivot s) * μ * MvPolynomial.eval (wHitPoint Y_i k_t T_w)
        (wRayD k_t (wRayI2 (wPivot t) k_t (wTensorValue A_m.1 k_t))) = _
  rw [hPftc0, hPftc1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_a hint_b]
  refine intervalIntegral.integral_congr fun u _ => by ring

private theorem t55c_defect_cochain_eq_wDelta
    [TrialClassHyp T_5_5_trial_ray_ode_defect_v1]
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_ft3_trial_schouten_v1]
    [TrialClassHyp T_5_weighted_realize_tensor]
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_5_double_primitive]
    [TrialClassHyp T_5_trial_ray_derivative]
    [TrialClassHyp T_6_amp_coeff_spatial_deriv]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ R : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀)
    (hCG : ∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i))
    (hDen : FT14LightStageDensityHyp trial_d r_pt d_trial)
    (hd0 : ∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1)
    (hCan : FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read)
    (hP_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0)
    (hR : 1 < R) (hTube : ∃ δ : ℝ, 0 < δ ∧ ∀ c : K5Chart, k5Tube δ R ⊆ trial_d.chart c)
    (n : ℕ) (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) :
    let T_strict := strictTrialRebundle trial_d T_read
    let A_m : d5SymTF n := ft3TrialSchoutenOf N T_read.lift.rawMetric (n + 2)
    trialActualDefectCochain N T_strict (n + 2) s t p =
      wDelta (wTrialPrimitive A_m.1) s t p := by
  intro T_strict A_m
  let g_trial := T_read.lift.rawMetric
  obtain ⟨δ, hδ, htube⟩ := hTube
  have hrpt : 0 < r_pt := hGraph.2.2.1
  obtain ⟨hg_an, hgdet⟩ := t55c_rawMetric_an_and_det hd0 hCan
  obtain ⟨hP_joint, hPcoeff_anOn⟩ := t55c_schouten_coeff_analyticOn N g_trial hg_an hgdet
  have hFT3_read : ft3TrialSchoutenReadout N g_trial (n + 2) A_m := by
    have hsym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
        g_trial q.1 q.2 a₁ b₁ = g_trial q.1 q.2 b₁ a₁ :=
      Filter.Eventually.of_forall fun q a₁ b₁ => hCan.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2 a₁ b₁
    have hflat : ∀ᶠ x in 𝓝 (0 : MPt), g_trial 0 x = FixedTangent.metric :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx =>
        hCan.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by rw [hd0 x hx]; norm_num)
    exact (t55c_hFT3 N _ T_read hCan.2.2.2.2.2.2.2.2.2.1 hP_nhds hsym hflat (n + 2) (by omega)).1
  have hODE := (t55c_hRayODE trial_d d_trial T_read hP hGraph hCG hDen hCan hP_nhds).2.2
  let k_t := wNullFrame t (p1p1Coord s t p)
  let P_top : MPt → ℂ := fun y =>
    ∑ b : Index, ∑ c : Index,
      ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) y b c) (N + 1) *
        k_t b * k_t c
  have hPtop_anOn : AnalyticOnNhd ℂ P_top (ball (0 : MPt) r_pt) := fun y hy =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        ((hPcoeff_anOn b c y hy).fun_mul analyticAt_const).fun_mul analyticAt_const
  obtain ⟨hScalar_ev, hScalar_an⟩ := t55c_defect_scalar_integral_eq trial_d d_trial T_strict g_trial
    hrpt hd0 hGraph.1 hR hδ htube s t hp P_top hPtop_anOn (fun _ => rfl)
    (hODE (trialK5Chart t) (trialK5Chart s))
  apply MvPolynomial.funext
  intro x
  rw [t55c_defect_cochain_eval_eq_integral N n T_strict s t p hrpt P_top hPtop_anOn hScalar_ev
      hScalar_an x,
    t55c_wDelta_eval_eq_integral hR A_m s t hp x]
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp only [P_top]
  rw [t55c_Ptop_radial_taylor hrpt g_trial A_m k_t hP_joint hPcoeff_anOn hFT3_read]

private theorem t55c_p1p1Overlap3_mem {R : ℝ} (hR : 1 < R) (s t v : P1P1Chart)
    {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap3 R s t v) :
    p ∈ p1p1Overlap R s t ∧ p ∈ p1p1Overlap R s v ∧ p1p1Coord s t p ∈ p1p1Overlap R t v := by
  have hst : p ∈ p1p1Overlap R s t :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inl h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inl h)⟩⟩
  have hsv : p ∈ p1p1Overlap R s v :=
    ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inr h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inr h)⟩⟩
  have htv : p1p1Coord s t p ∈ p1p1Overlap R t v := by
    have hR0 : 0 < R := zero_lt_one.trans hR
    refine ⟨?_, ?_⟩
    · by_cases h1 : s.1 = t.1
      · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]
        exact ⟨hp.1.1, fun h => hp.1.2 (Or.inr (h1 ▸ h))⟩
      · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
        have hlb : R⁻¹ < ‖p.1‖ := hp.1.2 (Or.inl h1)
        have hpos : 0 < ‖p.1‖ := (inv_pos.2 hR0).trans hlb
        refine ⟨(inv_lt_iff_one_lt_mul₀ hpos).2 (by
            simpa only [mul_comm] using (inv_lt_iff_one_lt_mul₀ hR0).1 hlb),
          fun _ => (inv_lt_inv₀ hR0 hpos).2 hp.1.1⟩
    · by_cases h2 : s.2 = t.2
      · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]
        exact ⟨hp.2.1, fun h => hp.2.2 (Or.inr (h2 ▸ h))⟩
      · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
        have hlb : R⁻¹ < ‖p.2‖ := hp.2.2 (Or.inl h2)
        have hpos : 0 < ‖p.2‖ := (inv_pos.2 hR0).trans hlb
        refine ⟨(inv_lt_iff_one_lt_mul₀ hpos).2 (by
            simpa only [mul_comm] using (inv_lt_iff_one_lt_mul₀ hR0).1 hlb),
          fun _ => (inv_lt_inv₀ hR0 hpos).2 hp.2.1⟩
  exact ⟨hst, hsv, htv⟩

private theorem t55c_clause1
    [TrialClassHyp T_5_5_trial_ray_ode_defect_v1]
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_ft3_trial_schouten_v1]
    [TrialClassHyp T_5_weighted_h1_equiv]
    [TrialClassHyp T_5_weighted_realize_tensor]
    [TrialClassHyp T_5_weighted_lift_comparison]
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_5_double_primitive]
    [TrialClassHyp T_5_trial_ray_derivative]
    [TrialClassHyp T_5_symbol_correction]
    [TrialClassHyp T_6_amp_coeff_spatial_deriv]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ R : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀)
    (hCG : ∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i))
    (hDen : FT14LightStageDensityHyp trial_d r_pt d_trial)
    (hd0 : ∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1)
    (hCan : FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read)
    (hP_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0)
    (hR : 1 < R) (hTube : ∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial_d.chart i) :
    let T_strict := strictTrialRebundle trial_d T_read
    let g_trial := T_read.lift.rawMetric
    HasNonCircularTrialOpticalClass R trial_d T_read ∧
    ∀ n : ℕ,
      let m := n + 2
      let r_m := trialActualDefectCochain N T_strict m
      let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
      (∀ s t : P1P1Chart, ∀ p ∈ p1p1Overlap R s t,
        r_m s t p = wDelta (wTrialPrimitive A_m.1) s t p) ∧
      ∃ (hr : WKernelZ1 R m r_m) (E : WWeightedH1 R m ≃ₗ[ℂ] D5Q m),
        let cls : D5Q m := E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))
        (∀ (r : wKernelCocycles R m) (A : d5SymTF n) (u : WChart0),
          WConnects R m r A.1 u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
        WConnects R m r_m A_m.1 (wTrialPrimitive A_m.1) ∧
        cls = Submodule.Quotient.mk A_m ∧
        d5SymbolD m cls = 0 ∧
        (∀ Z : D5W m,
          d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧
          d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
          (∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z →
            c = -d5L m cls + d5Iota m Z) ∧
          ∀ v : D5C m,
            -d5L m (cls + d5Obstruction m v) + d5Iota m (Z - d5Record m v) =
              (-d5L m cls + d5Iota m Z) - v) ∧
        (∀ (r' : WChart1) (v' : WChart0) (A' : d5SymTF n),
          WConnects R m r' A'.1 v' →
          (WSameClass R m r_m r' ↔ (Submodule.Quotient.mk A' : D5Q m) = cls)) := by
  intro T_strict g_trial
  have hrpt : 0 < r_pt := hGraph.2.2.1
  obtain ⟨hStrict, hDefN, -⟩ := t55c_hRayODE trial_d d_trial T_read hP hGraph hCG hDen hCan hP_nhds
  have hsym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      g_trial q.1 q.2 a₁ b₁ = g_trial q.1 q.2 b₁ a₁ :=
    Filter.Eventually.of_forall fun q a₁ b₁ => hCan.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2 a₁ b₁
  have hflat : ∀ᶠ x in 𝓝 (0 : MPt), g_trial 0 x = FixedTangent.metric :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx =>
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by rw [hd0 x hx]; norm_num)
  have hper_n : ∀ n : ℕ,
      let m := n + 2
      let r_m := trialActualDefectCochain N T_strict m
      let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
      (∀ s t : P1P1Chart, ∀ p ∈ p1p1Overlap R s t,
        r_m s t p = wDelta (wTrialPrimitive A_m.1) s t p) ∧
      WKernelZ1 R m r_m ∧
      WConnects R m r_m A_m.1 (wTrialPrimitive A_m.1) ∧
      d5SymbolD m (Submodule.Quotient.mk A_m : D5Q m) = 0 := by
    intro n m r_m A_m
    have heq : ∀ s t : P1P1Chart, ∀ p ∈ p1p1Overlap R s t,
        r_m s t p = wDelta (wTrialPrimitive A_m.1) s t p := fun s t p hp =>
      t55c_defect_cochain_eq_wDelta trial_d d_trial T_read hP hGraph hCG hDen hd0 hCan
        hP_nhds hR hTube n s t hp
    obtain ⟨hZ1_w, hConn_w⟩ := t55c_hRealize R n A_m.1 hR A_m.2
    have hZ1_r : WKernelZ1 R m r_m := by
      refine ⟨fun e => ⟨fun s t => (hZ1_w.1 e).1 s t |>.congr fun p hp => ?_,
        fun s t v p hp => ?_⟩, fun s t p hp => ?_⟩
      · exact congrArg (fun f : D5Poly => f.coeff e) (heq s t p hp)
      · obtain ⟨hst, hsv, htv⟩ := t55c_p1p1Overlap3_mem hR s t v hp
        have h0 := (hZ1_w.1 e).2 s t v p hp
        unfold p1p1CechDelta1 p1p1Read at h0 ⊢
        dsimp only at h0 ⊢
        rw [heq t v (p1p1Coord s t p) htv, heq s v p hsv, heq s t p hst]
        exact h0
      · rw [heq s t p hp]
        exact hZ1_w.2 s t p hp
    have hConn_r : WConnects R m r_m A_m.1 (wTrialPrimitive A_m.1) :=
      ⟨hConn_w.1, fun s t p hp => (heq s t p hp).symm, hConn_w.2.2⟩
    have hd5_zero : d5SymbolD m (Submodule.Quotient.mk A_m : D5Q m) = 0 :=
      (t55c_hFT3 N _ T_read hCan.2.2.2.2.2.2.2.2.2.1 hP_nhds hsym hflat m (by omega)).2
    exact ⟨heq, hZ1_r, hConn_r, hd5_zero⟩
  have hNonCirc : HasNonCircularTrialOpticalClass R trial_d T_read := by
    refine ⟨hStrict, hDefN, fun n => ?_⟩
    obtain ⟨-, hZ1_r, hConn_r, hd5_zero⟩ := hper_n n
    refine ⟨hZ1_r, fun E hE => ?_⟩
    have hEq := hE ⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩
      (ft3TrialSchoutenOf N g_trial (n + 2)) (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1)
      hConn_r
    exact ⟨hEq, by rw [hEq]; exact hd5_zero⟩
  refine ⟨hNonCirc, fun n => ?_⟩
  obtain ⟨heq, hZ1_r, hConn_r, hd5_zero⟩ := hper_n n
  obtain ⟨E, hE, -⟩ := t55c_hH1 R n hR
  refine ⟨heq, hZ1_r, E, hE, hConn_r, ?_, ?_, ?_, ?_⟩
  · exact hE ⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩
      (ft3TrialSchoutenOf N g_trial (n + 2)) (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1)
      hConn_r
  · have hEq := hE ⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩
      (ft3TrialSchoutenOf N g_trial (n + 2)) (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1)
      hConn_r
    rw [hEq]; exact hd5_zero
  · intro Z
    have hEq := hE ⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩
      (ft3TrialSchoutenOf N g_trial (n + 2)) (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1)
      hConn_r
    have hker : E (Submodule.Quotient.mk (⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩ :
        wKernelCocycles R (n + 2))) ∈ LinearMap.ker (d5SymbolD (n + 2)) := by
      rw [LinearMap.mem_ker, hEq]; exact hd5_zero
    rcases t55c_hSym (n + 2) (by omega) with
      ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSymCorr, hSymShift⟩
    obtain ⟨hO, hRec, hUniq⟩ := hSymCorr _ hker Z
    exact ⟨hO, hRec, hUniq, fun v => hSymShift _ hker Z v⟩
  · intro r' v' A' hConn'
    have hEq := hE ⟨trialActualDefectCochain N T_strict (n + 2), hZ1_r⟩
      (ft3TrialSchoutenOf N g_trial (n + 2)) (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1)
      hConn_r
    rw [hEq]
    exact t55c_hLiftCmp R n (trialActualDefectCochain N T_strict (n + 2)) r'
      (wTrialPrimitive (ft3TrialSchoutenOf N g_trial (n + 2)).1) v'
      (ft3TrialSchoutenOf N g_trial (n + 2)) A' hR hConn_r hConn'

/-! ## Section 5: Conformal trial-density lift independence (Clause 2) -/

private theorem t55c_appendixCSpatialHomogeneous_mem (m : ℕ) (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m F ∈ d5Hom m := by
  change MvPolynomial.IsHomogeneous (appendixCSpatialHomogeneous m F) m
  intro d hd
  change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m
  rw [← Finsupp.degree_eq_weight_one]
  by_contra hne
  have hcoeff : (appendixCSpatialHomogeneous m F).coeff d = 0 := by
    rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
    rcases lt_trichotomy d.degree m with hlt | heq | hgt
    · simp [hlt, hlt.trans (Nat.lt_succ_self _)]
    · exact absurd heq hne
    · simp [not_lt.mpr (Nat.succ_le_of_lt hgt), not_lt.mpr hgt.le]
  exact hd hcoeff

private theorem t55c_eval_d5PD_spatialHomogeneous
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_trial_ray_derivative]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    {F : MPt → ℂ} (hF : AnalyticAt ℂ F 0) (a : Index) (m : ℕ) (v : MPt) :
    MvPolynomial.eval v (d5PD a (appendixCSpatialHomogeneous (m + 1) (taylor F hF))) =
      ampTaylorCoeff (fun t : ℂ => coordPartial a F (t • v)) m := by
  let P : D5Poly := appendixCSpatialHomogeneous (m + 1) (taylor F hF)
  have hray_e : wRayD (Pi.single a 1) P = d5PD a P := by
    change (∑ b : Index, (Pi.single a (1 : ℂ) : MPt) b • MvPolynomial.pderiv b P) =
      MvPolynomial.pderiv a P
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hLHS : deriv (fun s : ℂ => MvPolynomial.eval (wHitPoint v (Pi.single a 1) s) P) 0 =
      MvPolynomial.eval v (d5PD a P) := by
    have h0 : wHitPoint v (Pi.single a 1) 0 = v := funext fun b => by simp [wHitPoint]
    have hd := (t55c_hRayDeriv P (Pi.single a 1) v 0).deriv
    rwa [h0, hray_e] at hd
  have hfun_eq : (fun s : ℂ => MvPolynomial.eval (wHitPoint v (Pi.single a 1) s) P) =
      fun s : ℂ => ampTaylorCoeff (fun t : ℂ => F (t • wHitPoint v (Pi.single a 1) s)) (m + 1) :=
    funext fun s => t55c_hRadial F hF (m + 1) (wHitPoint v (Pi.single a 1) s)
  let H : ℂ × ℂ → ℂ := fun q => F (q.1 • wHitPoint v (Pi.single a 1) q.2)
  have hHA : AnalyticAt ℂ H (0, 0) :=
    AnalyticAt.comp (g := F) (f := fun q : ℂ × ℂ => q.1 • wHitPoint v (Pi.single a 1) q.2)
      (by simpa only [zero_smul] using hF)
      (analyticAt_fst.smul (AnalyticAt.pi fun b =>
        analyticAt_const.fun_add (analyticAt_snd.fun_mul analyticAt_const)))
  have hder_eq : deriv (fun s : ℂ => ampTaylorCoeff (fun t : ℂ => H (t, s)) (m + 1)) 0 =
      ampTaylorCoeff (fun t : ℂ => deriv (fun s : ℂ => H (t, s)) 0) (m + 1) :=
    (t55c_hJC.2.1.2.2.1 hHA (m + 1)).2
  have hH_s_ev : (fun t : ℂ => deriv (fun s : ℂ => H (t, s)) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => t * coordPartial a F (t • v) := by
    have hcont : ContinuousAt (fun t : ℂ => t • v) 0 := continuousAt_id.smul continuousAt_const
    refine (hcont.eventually (by simpa only [zero_smul] using hF.eventually_analyticAt)).mono fun t ht => ?_
    dsimp only
    have hsh : (fun s : ℂ => H (t, s)) = fun s => F (shift (t • v) a (t * s)) := funext fun s => by
      dsimp only [H]
      congr 1; funext b
      by_cases hb : b = a
      · subst hb; simp [wHitPoint, shift]; ring
      · simp [wHitPoint, shift, hb]
    rw [hsh]
    have hshift_d : HasDerivAt (fun u : ℂ => shift (t • v) a u) (Pi.single a 1) 0 := by
      have he : shift (t • v) a = fun u : ℂ => t • v + u • Pi.single a (1 : ℂ) :=
        funext fun u => funext fun b => by
          by_cases hb : b = a
          · subst hb; simp [shift]
          · simp [shift, hb]
      rw [he]
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add (t • v)
    have h1 : HasDerivAt (fun u : ℂ => F (shift (t • v) a u)) (coordPartial a F (t • v)) 0 := by
      have hfd : HasDerivAt (fun u : ℂ => F (shift (t • v) a u))
          (fderiv ℂ F (t • v) (Pi.single a 1)) 0 :=
        ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hshift_d (shift_zero _ _).symm
      rw [coordPartial, hfd.deriv]
      exact hfd
    have h2 : HasDerivAt (fun s : ℂ => t * s) t 0 := by
      have h := (hasDerivAt_id' (0 : ℂ)).const_mul t
      rwa [mul_one] at h
    have hcomp := h1.scomp_of_eq 0 h2 (mul_zero t).symm
    simpa only [Function.comp_def, smul_eq_mul] using hcomp.deriv
  have hFpdA : AnalyticAt ℂ (fun t : ℂ => coordPartial a F (t • v)) 0 := by
    have hpd : AnalyticAt ℂ (coordPartial a F) 0 := by
      have hF2 : AnalyticAt ℂ (fun p : ℂ × MPt => F p.2) ((0 : ℂ), (0 : MPt)) :=
        AnalyticAt.comp (g := F) (f := fun p : ℂ × MPt => p.2) hF analyticAt_snd
      have h1 := MultiParameterNativeJets.analyticAt_coordinatePartial hF2 a
      exact AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a F p.2)
        (f := fun y : MPt => ((0 : ℂ), y)) h1 (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp (g := coordPartial a F) (f := fun t : ℂ => t • v)
      (by simpa only [zero_smul] using hpd) (analyticAt_id.smul analyticAt_const)
  rw [← hLHS, hfun_eq, hder_eq]
  have heq := (t55c_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m + 1) _ _).1
    (t55c_hJC.1.2.1 (m + 1) hH_s_ev) (m + 1) le_rfl
  rw [heq, t55c_ampTaylorCoeff_id_mul hFpdA m]

private theorem t55c_eval_d5Hess0 (v : MPt) (fm : D5Poly) (b c : Index) :
    MvPolynomial.eval v (d5Hess0 fm b c) =
      MvPolynomial.eval v (d5PD b (d5PD c fm)) -
        (1 / 4 : ℂ) * (FixedTangent.metric b c *
          ∑ a : Index, ∑ d : Index,
            FixedTangent.metricInverse a d * MvPolynomial.eval v (d5PD a (d5PD d fm))) := by
  have h1 : d5Hess0 fm b c = d5PD b (d5PD c fm) -
      (1 / 4 : ℂ) • (FixedTangent.metric b c •
        ∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d • d5PD a (d5PD d fm)) := by
    simp only [d5Hess0, d5TF, d5Hess, d5EtaMul, d5Trace, d5Ev2, d5Ev1, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply]
  rw [h1, map_sub, t55c_eval_smul, t55c_eval_smul, map_sum]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [t55c_eval_smul]

private theorem t55c_clause2
    [TrialClassHyp T_5_5_trial_ray_ode_defect_v1]
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_ft3_trial_schouten_v1]
    [TrialClassHyp T_5_weighted_h1_equiv]
    [TrialClassHyp T_5_weighted_realize_tensor]
    [TrialClassHyp T_5_weighted_lift_comparison]
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_5_double_primitive]
    [TrialClassHyp T_5_trial_ray_derivative]
    [TrialClassHyp T_5_symbol_correction]
    [TrialClassHyp T_5_ft13_linearized_curvature_v1]
    [TrialClassHyp T_6_amp_coeff_spatial_deriv]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ R : ℝ} (d₁ : ℂ → MPt → ℂ) (f : MPt → ℂ)
    (T₁ T₂ : SourceStageReadout) (den₂ : MPt → JetAlgebra (N + 1))
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀)
    (hCG : ∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i))
    (hDen₁ : FT14LightStageDensityHyp trial_d r_pt d₁)
    (hd₁0 : ∀ x ∈ Metric.ball (0 : MPt) r_pt, d₁ 0 x = 1)
    (hf : ∀ x ∈ Metric.ball (0 : MPt) r_pt, AnalyticAt ℂ f x)
    (hDen₂ : FT14LightStageDensityHyp { trial_d with density := den₂ } r_pt
      (fun ε x => d₁ ε x + ε ^ (N + 1) * f x))
    (hCan₁ : FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d₁ ft14LightConstBundle T₁)
    (hCan₂ : FT14CanonicalReadoutData { trial_d with density := den₂ } r_pt r_dir ρ₀
      (fun ε x => d₁ ε x + ε ^ (N + 1) * f x) ft14LightConstBundle T₂)
    (hP₁_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T₁.lift.rawMetric ε) x b c) = 0)
    (hR : 1 < R) (hTube : ∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial_d.chart i) :
    let trial₂ : GenerationStage (N + 1) := { trial_d with density := den₂ }
    HasNonCircularTrialOpticalClass R trial_d T₁ ∧
    HasNonCircularTrialOpticalClass R trial₂ T₂ ∧
    ∀ n : ℕ,
      let m := n + 2
      let r₁ := trialActualDefectCochain N (strictTrialRebundle trial_d T₁) m
      let r₂ := trialActualDefectCochain N (strictTrialRebundle trial₂ T₂) m
      WSameClass R m r₁ r₂ ∧
      (Submodule.Quotient.mk (ft3TrialSchoutenOf N T₂.lift.rawMetric m) : D5Q m) =
        Submodule.Quotient.mk (ft3TrialSchoutenOf N T₁.lift.rawMetric m) := by
  intro trial₂
  let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * f x
  have hrpt : 0 < r_pt := hGraph.2.2.1
  let A : ℂ → MetricField := trialMetricOfGraph (fun e => ft4GraphLift trial_d.graph e (false, false))
  have hA_an : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x) := fun x hx a b => by
    have h1 := hCan₁.2.2.2.2.2.2.2.2.2.2.1.2.2.1 x (by rw [hCan₁.1]; exact hx) a b
    rwa [hCan₁.2.2.2.2.2.1] at h1
  have hA0 : ∀ x ∈ ball (0 : MPt) r_pt, A 0 x = FixedTangent.metric := fun x hx => by
    have h1 := t55c_hJC.2.2.2.2.2.2.1 trial_d d₁ ft14LightConstBundle T₁ hGraph hCan₁ hx
    rwa [hCan₁.2.2.2.2.2.1] at h1
  have hd₂0 : ∀ x ∈ ball (0 : MPt) r_pt, d₂ 0 x = 1 := fun x hx => by
    simp [d₂, hd₁0 x hx, zero_pow (Nat.succ_ne_zero N)]
  have hConf := (t55c_hLinCurv.2.2.1 (N := N) isOpen_ball (fun x hx => (hDen₁ x hx).1) hf hA_an hd₁0 hA0).1
  have hg₁_eq : T₁.lift.rawMetric = fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x := by
    rw [hCan₁.2.2.2.2.2.2.1]; rfl
  have hg₂_eq : T₂.lift.rawMetric = fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x := by
    rw [hCan₂.2.2.2.2.2.2.1]; rfl
  have hP₂_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T₂.lift.rawMetric ε) x b c) = 0 := by
    filter_upwards [hP₁_nhds, isOpen_ball.mem_nhds (mem_ball_self hrpt)] with x hx₁ hx_in b c
    rw [hg₂_eq, (hConf x hx_in b c).1, ← hg₁_eq]
    exact hx₁ b c
  have hC1 := t55c_clause1 trial_d d₁ T₁ hP hGraph hCG hDen₁ hd₁0 hCan₁ hP₁_nhds hR hTube
  have hC2 := t55c_clause1 trial₂ d₂ T₂ hP hGraph hCG hDen₂ hd₂0 hCan₂ hP₂_nhds hR hTube
  refine ⟨hC1.1, hC2.1, fun n => ?_⟩
  let m := n + 2
  let A₁ : d5SymTF n := ft3TrialSchoutenOf N T₁.lift.rawMetric m
  let A₂ : d5SymTF n := ft3TrialSchoutenOf N T₂.lift.rawMetric m
  have hsym₁ : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      T₁.lift.rawMetric q.1 q.2 a₁ b₁ = T₁.lift.rawMetric q.1 q.2 b₁ a₁ :=
    Filter.Eventually.of_forall fun q a₁ b₁ => hCan₁.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2 a₁ b₁
  have hflat₁ : ∀ᶠ x in 𝓝 (0 : MPt), T₁.lift.rawMetric 0 x = FixedTangent.metric :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx =>
      hCan₁.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by rw [hd₁0 x hx]; norm_num)
  have hsym₂ : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      T₂.lift.rawMetric q.1 q.2 a₁ b₁ = T₂.lift.rawMetric q.1 q.2 b₁ a₁ :=
    Filter.Eventually.of_forall fun q a₁ b₁ => hCan₂.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2 a₁ b₁
  have hflat₂ : ∀ᶠ x in 𝓝 (0 : MPt), T₂.lift.rawMetric 0 x = FixedTangent.metric :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx =>
      hCan₂.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx (by change d₂ 0 x ^ 2 = 1; rw [hd₂0 x hx]; norm_num)
  have hR1 : ft3TrialSchoutenReadout N T₁.lift.rawMetric m A₁ :=
    (t55c_hFT3 N _ T₁ hCan₁.2.2.2.2.2.2.2.2.2.1 hP₁_nhds hsym₁ hflat₁ m (by omega)).1
  have hR2 : ft3TrialSchoutenReadout N T₂.lift.rawMetric m A₂ :=
    (t55c_hFT3 N _ T₂ hCan₂.2.2.2.2.2.2.2.2.2.1 hP₂_nhds hsym₂ hflat₂ m (by omega)).1
  -- Show `A₂.1 - A₁.1 = d5Hess0 f_{n+2}`
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (mem_ball_self hrpt)
  let fm : D5Poly := appendixCSpatialHomogeneous (n + 2) (taylor f hf0)
  have hfm_mem : fm ∈ d5Hom (n + 2) := t55c_appendixCSpatialHomogeneous_mem (n + 2) (taylor f hf0)
  have hpd_an : ∀ c : Index, AnalyticAt ℂ (coordPartial c f) 0 := fun c => by
    have hf2 : AnalyticAt ℂ (fun p : ℂ × MPt => f p.2) ((0 : ℂ), (0 : MPt)) :=
      AnalyticAt.comp (g := f) (f := fun p : ℂ × MPt => p.2) hf0 analyticAt_snd
    have h1 := MultiParameterNativeJets.analyticAt_coordinatePartial hf2 c
    exact AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c f p.2)
      (f := fun y : MPt => ((0 : ℂ), y)) h1 (analyticAt_const.prod analyticAt_id)
  have hpd2_eval : ∀ b c : Index, ∀ v : MPt,
      MvPolynomial.eval v (d5PD b (d5PD c fm)) =
        ampTaylorCoeff (fun t : ℂ => coordPartial b (coordPartial c f) (t • v)) n := by
    intro b c v
    have hc_poly : d5PD c fm = appendixCSpatialHomogeneous (n + 1) (taylor (coordPartial c f) (hpd_an c)) := by
      apply MvPolynomial.funext; intro w
      rw [t55c_eval_d5PD_spatialHomogeneous hf0 c (n + 1) w,
        t55c_hRadial (coordPartial c f) (hpd_an c) (n + 1) w]
    rw [hc_poly]
    exact t55c_eval_d5PD_spatialHomogeneous (hpd_an c) b n v
  have hdiff_eq : A₂.1 - A₁.1 = d5Hess0 fm := by
    funext b c
    apply MvPolynomial.funext
    intro v
    have hP1J : AnalyticAt ℂ (fun q : ℂ × ℂ =>
        generationTraceFreeSchouten (T₁.lift.rawMetric q.1) (q.2 • v) b c) (0, 0) := by
      have hg1A : ∀ a' b' : Index, AnalyticAt ℂ (fun q : ℂ × MPt => T₁.lift.rawMetric q.1 q.2 a' b') (0, 0) :=
        fun a' b' => (hCan₁.2.2.2.2.2.2.2.2.2.1.2.2.2.1 0 (by rw [hCan₁.1]; exact mem_ball_self hrpt)).2 a' b'
      have hdet1 : (T₁.lift.rawMetric 0 0).det ≠ 0 := by
        have hAdet := (hCan₁.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 0 (by rw [hCan₁.1]; exact mem_ball_self hrpt)).1
        have hAeq : T₁.lift.auxMetric 0 0 = T₁.lift.rawMetric 0 0 := by
          rw [hCan₁.2.2.2.2.2.1, hCan₁.2.2.2.2.2.2.1]
          unfold ft5RawOfAux; rw [hd₁0 0 (mem_ball_self hrpt)]; simp
        rwa [← hAeq]
      exact AnalyticAt.comp (g := fun q : ℂ × MPt => generationTraceFreeSchouten (T₁.lift.rawMetric q.1) q.2 b c)
        (f := fun q : ℂ × ℂ => (q.1, q.2 • v))
        (by simpa only [zero_smul] using t55c_schouten_joint_analyticAt T₁.lift.rawMetric 0 hg1A hdet1 b c)
        (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))
    have hP2J : AnalyticAt ℂ (fun q : ℂ × ℂ =>
        generationTraceFreeSchouten (T₂.lift.rawMetric q.1) (q.2 • v) b c) (0, 0) := by
      have hg2A : ∀ a' b' : Index, AnalyticAt ℂ (fun q : ℂ × MPt => T₂.lift.rawMetric q.1 q.2 a' b') (0, 0) :=
        fun a' b' => (hCan₂.2.2.2.2.2.2.2.2.2.1.2.2.2.1 0 (by rw [hCan₂.1]; exact mem_ball_self hrpt)).2 a' b'
      have hdet2 : (T₂.lift.rawMetric 0 0).det ≠ 0 := by
        have hAdet := (hCan₂.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 0 (by rw [hCan₂.1]; exact mem_ball_self hrpt)).1
        have hAeq : T₂.lift.auxMetric 0 0 = T₂.lift.rawMetric 0 0 := by
          rw [hCan₂.2.2.2.2.2.1, hCan₂.2.2.2.2.2.2.1]
          unfold ft5RawOfAux
          have h1 : (fun ε x => d₁ ε x + ε ^ (N + 1) * f x) 0 0 = 1 := hd₂0 0 (mem_ball_self hrpt)
          rw [h1]; simp
        rwa [← hAeq]
      exact AnalyticAt.comp (g := fun q : ℂ × MPt => generationTraceFreeSchouten (T₂.lift.rawMetric q.1) q.2 b c)
        (f := fun q : ℂ × ℂ => (q.1, q.2 • v))
        (by simpa only [zero_smul] using t55c_schouten_joint_analyticAt T₂.lift.rawMetric 0 hg2A hdet2 b c)
        (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))
    have hA_sub : MvPolynomial.eval v ((A₂.1 - A₁.1) b c) =
        ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε =>
          generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c -
          generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1)) n := by
      change MvPolynomial.eval v (A₂.1 b c - A₁.1 b c) = _
      rw [map_sub, hR2 b c v, hR1 b c v, Nat.add_sub_cancel,
        ← t55c_ampTaylorCoeff_comm hP2J (N + 1) n, ← t55c_ampTaylorCoeff_comm hP1J (N + 1) n]
      have h1A : AnalyticAt ℂ (fun t : ℂ => ampTaylorCoeff (fun ε =>
          generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1)) 0 :=
        (t55c_hJC.2.1.2.2.1 hP1J (N + 1)).1
      have h2A : AnalyticAt ℂ (fun t : ℂ => ampTaylorCoeff (fun ε =>
          generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c) (N + 1)) 0 :=
        (t55c_hJC.2.1.2.2.1 hP2J (N + 1)).1
      have hsub1 : ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε =>
            generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c) (N + 1)) n -
          ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε =>
            generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1)) n =
          ampTaylorCoeff (fun t : ℂ =>
            ampTaylorCoeff (fun ε => generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c) (N + 1) -
            ampTaylorCoeff (fun ε => generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1)) n :=
        (t55c_ampTaylorCoeff_sub h2A h1A n).symm
      rw [hsub1]
      have hev_t : (fun t : ℂ =>
            ampTaylorCoeff (fun ε => generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c) (N + 1) -
            ampTaylorCoeff (fun ε => generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1))
          =ᶠ[𝓝 (0 : ℂ)] fun t : ℂ => ampTaylorCoeff (fun ε =>
            generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c -
            generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1) := by
        have hcont : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) 0 :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hcont.eventually hP1J.eventually_analyticAt,
          hcont.eventually hP2J.eventually_analyticAt] with t ht1 ht2
        have h1ε : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) 0 :=
          AnalyticAt.comp (g := fun q : ℂ × ℂ => generationTraceFreeSchouten (T₁.lift.rawMetric q.1) (q.2 • v) b c)
            (f := fun ε => (ε, t)) ht1 (analyticAt_id.prod analyticAt_const)
        have h2ε : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c) 0 :=
          AnalyticAt.comp (g := fun q : ℂ × ℂ => generationTraceFreeSchouten (T₂.lift.rawMetric q.1) (q.2 • v) b c)
            (f := fun ε => (ε, t)) ht2 (analyticAt_id.prod analyticAt_const)
        simp only [ampTaylorCoeff, iteratedDeriv_fun_sub h2ε.contDiffAt h1ε.contDiffAt, smul_sub]
      exact (t55c_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n _ _).1 (t55c_hJC.1.2.1 n hev_t) n le_rfl
    rw [hA_sub]
    have hconf_ev : (fun t : ℂ => ampTaylorCoeff (fun ε =>
          generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) b c -
          generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) b c) (N + 1))
        =ᶠ[𝓝 (0 : ℂ)] fun t : ℂ =>
          coordPartial b (coordPartial c f) (t • v) -
            (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) *
              FixedTangent.metric b c := by
      have hcont : ContinuousAt (fun t : ℂ => t • v) 0 := continuousAt_id.smul continuousAt_const
      have hball_ev : ∀ᶠ y in 𝓝 ((0 : ℂ) • v), y ∈ ball (0 : MPt) r_pt := by
        rw [zero_smul]
        exact isOpen_ball.mem_nhds (mem_ball_self hrpt)
      refine (hcont.eventually hball_ev).mono fun t ht => ?_
      rw [hg₁_eq, hg₂_eq]
      exact (hConf (t • v) ht b c).2
    rw [(t55c_hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n _ _).1 (t55c_hJC.1.2.1 n hconf_ev) n le_rfl]
    have hpd2_0 : ∀ p q : Index, AnalyticAt ℂ (coordPartial p (coordPartial q f)) 0 := fun p q => by
      have hq2 : AnalyticAt ℂ (fun u : ℂ × MPt => coordPartial q f u.2) ((0 : ℂ), (0 : MPt)) :=
        AnalyticAt.comp (g := coordPartial q f) (f := fun u : ℂ × MPt => u.2) (hpd_an q) analyticAt_snd
      have h1 := MultiParameterNativeJets.analyticAt_coordinatePartial hq2 p
      exact AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial p (coordPartial q f) u.2)
        (f := fun y : MPt => ((0 : ℂ), y)) h1 (analyticAt_const.prod analyticAt_id)
    have hpd2_an : ∀ p q : Index, AnalyticAt ℂ (fun t : ℂ => coordPartial p (coordPartial q f) (t • v)) 0 :=
      fun p q => AnalyticAt.comp (g := coordPartial p (coordPartial q f)) (f := fun t : ℂ => t • v)
        (by simpa only [zero_smul] using hpd2_0 p q) (analyticAt_id.smul analyticAt_const)
    have htr_an : AnalyticAt ℂ (fun t : ℂ =>
        (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) *
          FixedTangent.metric b c) 0 :=
      (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          analyticAt_const.fun_mul (hpd2_an a d))).fun_mul analyticAt_const
    have hsub2 : ampTaylorCoeff (fun t : ℂ =>
          coordPartial b (coordPartial c f) (t • v) -
            (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) *
              FixedTangent.metric b c) n =
        ampTaylorCoeff (fun t => coordPartial b (coordPartial c f) (t • v)) n -
        ampTaylorCoeff (fun t =>
          ((1 / 4 : ℂ) * FixedTangent.metric b c) *
            ∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) n := by
      have he : (fun t : ℂ =>
            (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) *
              FixedTangent.metric b c) =
          fun t : ℂ => ((1 / 4 : ℂ) * FixedTangent.metric b c) *
            ∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v) :=
        funext fun _ => by ring
      rw [← he]
      simp only [ampTaylorCoeff, iteratedDeriv_fun_sub (hpd2_an b c).contDiffAt htr_an.contDiffAt, smul_sub]
    have hsum_eq : ampTaylorCoeff (fun t : ℂ =>
          ∑ a : Index, ∑ d : Index,
            FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v)) n =
        ∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d *
            ampTaylorCoeff (fun t : ℂ => coordPartial a (coordPartial d f) (t • v)) n := by
      rw [t55c_ampTaylorCoeff_sum Finset.univ
        (fun a t => ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v))
        (fun a _ => Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          analyticAt_const.fun_mul (hpd2_an a d)) n]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [t55c_ampTaylorCoeff_sum Finset.univ
        (fun d t => FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) (t • v))
        (fun d _ => analyticAt_const.fun_mul (hpd2_an a d)) n]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [t55c_ampTaylorCoeff_const_mul]
    rw [hsub2, t55c_ampTaylorCoeff_const_mul, hsum_eq, t55c_eval_d5Hess0]
    simp_rw [hpd2_eval]
    ring
  have hQ_eq : (Submodule.Quotient.mk A₂ : D5Q m) = Submodule.Quotient.mk A₁ := by
    rw [Submodule.Quotient.eq]
    change A₂.1 - A₁.1 ∈ d5HessImage m
    rw [hdiff_eq]
    exact ⟨fm, hfm_mem, rfl⟩
  obtain ⟨-, hr₁, E₁, -, hConn₁, hcls₁, -, -, hLift₁⟩ := hC1.2 n
  obtain ⟨-, -, -, -, hConn₂, -, -, -, -⟩ := hC2.2 n
  exact ⟨(hLift₁ _ _ A₂ hConn₂).2 (hQ_eq.trans hcls₁.symm), hQ_eq⟩

/-! ## Section 6: Block I-A integration (`T_5_9_family_s4_uniform_sources_v1`, Clause 3) -/

private theorem t55c_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem t55c_clause3
    [TrialClassHyp T_5_5_trial_ray_ode_defect_v1]
    [TrialClassHyp T_5_ft14_step_jet_calculus_v1]
    [TrialClassHyp T_5_ft3_trial_schouten_v1]
    [TrialClassHyp T_5_weighted_h1_equiv]
    [TrialClassHyp T_5_weighted_realize_tensor]
    [TrialClassHyp T_5_weighted_lift_comparison]
    [TrialClassHyp T_5_weighted_overlap]
    [TrialClassHyp T_5_weighted_ray_transition]
    [TrialClassHyp T_5_double_primitive]
    [TrialClassHyp T_5_trial_ray_derivative]
    [TrialClassHyp T_5_symbol_correction]
    [TrialClassHyp T_5_9_family_s4_uniform_sources_v1]
    [TrialClassHyp T_6_amp_coeff_spatial_deriv]
    [TrialClassHyp T_c_1_spatial_radial_eval]
    [TrialClassHyp T_holo_interval_integral_fderiv]
    [TrialClassHyp T_holo_osgood]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {trial : GenerationParam k → GenerationStage (N + 1)}
    (hP59 : IsP59RepairPresentation P)
    (ha : IsGenerationInput a)
    (hV'open : IsOpen V') (hV'comp : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hG : IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial)
    (hrt3 : r_t < (3 : ℝ)) (hrpt_le : r_pt_t ≤ rPt)
    (hrest : ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_t,
        restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q) :
    let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    let schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2) := fun p =>
      ft3TrialSchoutenOf N (g_trial p)
    let record : GenerationParam k → (m : ℕ) → D5W m := fun p m =>
      trialCoefficientRecord (g_trial p) (N + 1) (m - 2)
    let trial_filled : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial_d p with
        trialSchouten := schouten p
        opticalClass := fun m => Submodule.Quotient.mk (schouten p m)
        trialRecord := record p }
    ∃ (T_read : GenerationParam k → SourceStageReadout) (L_pot J_pot H_rec D_rec : ℝ),
      0 ≤ L_pot ∧ 0 ≤ J_pot ∧ 0 ≤ H_rec ∧ 0 ≤ D_rec ∧
      (∀ p ∈ V',
        FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (d_trial p)
          ft14LightConstBundle (T_read p) ∧
        HasNonCircularTrialOpticalClass r_t (trial_d p) (T_read p) ∧
        ∀ n : ℕ,
          let m := n + 2
          let r_m := trialActualDefectCochain N (strictTrialRebundle (trial_d p) (T_read p)) m
          ∃ hr : WKernelZ1 r_t m r_m,
            ∀ E : WWeightedH1 r_t m ≃ₗ[ℂ] D5Q m,
              (∀ (r : wKernelCocycles r_t m) (A : d5SymTF n) (u : WChart0),
                WConnects r_t m r A.1 u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
              E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles r_t m)) =
                (trial_filled p).opticalClass m ∧
              d5SymbolD m (E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles r_t m))) = 0) ∧
      (∀ p ∈ V', ∀ m : ℕ, ∃ h : d5SymTF (m + 2),
        d5Obstruction (m + 2) (Submodule.Quotient.mk h) = (trial_filled p).opticalClass (m + 2) ∧
        ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
          ‖MvPolynomial.eval x (h.1 i j)‖ ≤ L_pot * J_pot ^ m) ∧
      (∀ p ∈ V', ∀ m i j : ℕ,
        ‖residuePlusComp m ((trial_filled p).trialRecord (m + 2)).1 i j‖ ≤
          (m.factorial : ℝ) * H_rec * D_rec ^ m ∧
        ‖residueMinusComp m ((trial_filled p).trialRecord (m + 2)).2 i j‖ ≤
          (m.factorial : ℝ) * H_rec * D_rec ^ m) ∧
      (∀ (m : ℕ) (i j : K5Chart),
        DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt =>
            fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
          (V' ×ˢ supplementTubeOverlap δ_t r_t j i)) := by
  intro trial_d d_trial g_trial schouten record trial_filled
  obtain ⟨T_read, L_pot, J_pot, H_rec, D_rec, hL, hJ, hH, hD, hFiber, hPotBd, hRecBd, hWtDiff⟩ :=
    t55c_hBlockIA hP59 ha hV'open hV'comp hV'sub hS hG hrt3 hrpt_le hrest
  rcases hS with ⟨-, -, -, -, -, -, -, -, -, -, -, -, hDenFlat, -, -, -, -, -, -, -, -⟩
  rcases hG with ⟨⟨hδt, hrt1, hChOv, -, -, hCG_G, -, -, -⟩, -, -, -, hGraph_G, -, -⟩
  refine ⟨T_read, L_pot, J_pot, H_rec, D_rec, hL, hJ, hH, hD, ?_, hPotBd, hRecBd, hWtDiff⟩
  intro p hp
  have hpV : p ∈ V := hV'sub (subset_closure hp)
  obtain ⟨hCan, hP0, -, -, -, -⟩ := hFiber p hp
  have hd0 : ∀ x ∈ ball (0 : MPt) r_pt_t, d_trial p 0 x = 1 := fun x hx => by
    dsimp only [d_trial, ft4LiftedDensity]
    rw [t55c_hJC.1.1 (N + 1), t55c_residue_jetCoeffLift]
    exact (hDenFlat p hpV x (ball_subset_ball hrpt_le hx)).1
  have hDen : FT14LightStageDensityHyp (trial_d p) r_pt_t (d_trial p) := fun x hx => by
    have hA : AnalyticAt ℂ (fun q : ℂ × MPt => d_trial p q.1 q.2) (0, x) := by
      have h1 := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 x (by rw [hCan.1]; exact hx)).1
      rwa [hCan.2.2.2.2.1] at h1
    have htr : (trial_d p).density x = jetTrunc (N + 1) (fun ε => d_trial p ε x) := by
      have h1 := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.1 x (by rw [hCan.1]; exact hx)).1
      rwa [hCan.2.2.2.2.1] at h1
    exact ⟨hA, by rw [hd0 x hx]; exact one_ne_zero, htr⟩
  have hP_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten ((T_read p).lift.rawMetric ε) x b c) = 0 := by
    rw [hCan.2.2.2.2.2.2.1]
    exact hP0
  have hTube : ∃ δ' : ℝ, 0 < δ' ∧ ∀ c : K5Chart, k5Tube δ' r_t ⊆ (trial_d p).chart c :=
    ⟨δ_t, hδt, fun c => by change k5Tube δ_t r_t ⊆ (trial p).chart c; rw [(hChOv p hpV).1]⟩
  have hNC := (t55c_clause1 (trial_d p) (d_trial p) (T_read p) hP59.1 (hGraph_G p hpV)
    (hCG_G p hpV) hDen hd0 hCan hP_nhds hrt1 hTube).1
  refine ⟨hCan, hNC, fun n => ?_⟩
  obtain ⟨hr, hE_all⟩ := hNC.2.2 n
  refine ⟨hr, fun E hE => ?_⟩
  obtain ⟨hEq, hD0⟩ := hE_all E hE
  have hg_eq : (T_read p).lift.rawMetric = g_trial p := hCan.2.2.2.2.2.2.1
  rw [hg_eq] at hEq
  exact ⟨hEq, hD0⟩

@[expose] public section

theorem S_5_5_actual_defect_to_schouten_class_v1_v1
    (h_ray : T_5_5_trial_ray_ode_defect_v1)
    (h_jc : T_5_ft14_step_jet_calculus_v1)
    (h_ft3 : T_5_ft3_trial_schouten_v1)
    (h_h1 : T_5_weighted_h1_equiv)
    (h_real : T_5_weighted_realize_tensor)
    (h_lift : T_5_weighted_lift_comparison)
    (h_ov : T_5_weighted_overlap)
    (h_rt : T_5_weighted_ray_transition)
    (h_dp : T_5_double_primitive)
    (h_rd : T_5_trial_ray_derivative)
    (h_sym : T_5_symbol_correction)
    (h_lin : T_5_ft13_linearized_curvature_v1)
    (h_bia : T_5_9_family_s4_uniform_sources_v1)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_rad : T_c_1_spatial_radial_eval)
    (h_ifd : T_holo_interval_integral_fderiv)
    (h_osg : T_holo_osgood) :
    T_5_5_actual_defect_to_schouten_class_v1 := by
  have : TrialClassHyp T_5_5_trial_ray_ode_defect_v1 := ⟨h_ray⟩
  have : TrialClassHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  have : TrialClassHyp T_5_ft3_trial_schouten_v1 := ⟨h_ft3⟩
  have : TrialClassHyp T_5_weighted_h1_equiv := ⟨h_h1⟩
  have : TrialClassHyp T_5_weighted_realize_tensor := ⟨h_real⟩
  have : TrialClassHyp T_5_weighted_lift_comparison := ⟨h_lift⟩
  have : TrialClassHyp T_5_weighted_overlap := ⟨h_ov⟩
  have : TrialClassHyp T_5_weighted_ray_transition := ⟨h_rt⟩
  have : TrialClassHyp T_5_double_primitive := ⟨h_dp⟩
  have : TrialClassHyp T_5_trial_ray_derivative := ⟨h_rd⟩
  have : TrialClassHyp T_5_symbol_correction := ⟨h_sym⟩
  have : TrialClassHyp T_5_ft13_linearized_curvature_v1 := ⟨h_lin⟩
  have : TrialClassHyp T_5_9_family_s4_uniform_sources_v1 := ⟨h_bia⟩
  have : TrialClassHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : TrialClassHyp T_c_1_spatial_radial_eval := ⟨h_rad⟩
  have : TrialClassHyp T_holo_interval_integral_fderiv := ⟨h_ifd⟩
  have : TrialClassHyp T_holo_osgood := ⟨h_osg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro N P trial_d r_pt r_dir ρ₀ R d_trial T_read hP hGraph hCG hDen hd0 hCan hP_nhds hR hTube
    exact t55c_clause1 trial_d d_trial T_read hP hGraph hCG hDen hd0 hCan hP_nhds hR hTube
  · intro N P trial_d r_pt r_dir ρ₀ R d₁ f T₁ T₂ den₂ d₂ trial₂ hP hGraph hCG hDen₁ hd₁0 hf hDen₂
      hCan₁ hCan₂ hP₁_nhds hR hTube
    exact t55c_clause2 trial_d d₁ f T₁ T₂ den₂ hP hGraph hCG hDen₁ hd₁0 hf hDen₂
      hCan₁ hCan₂ hP₁_nhds hR hTube
  · intro k N P a V V' δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t S_prev trial
      hP59 ha hV'open hV'comp hV'sub hS hG hrt3 hrpt_le hrest
    exact t55c_clause3 hP59 ha hV'open hV'comp hV'sub hS hG hrt3 hrpt_le hrest

end

end ProjectiveTwistorEinsteinGerms.Cards

end
