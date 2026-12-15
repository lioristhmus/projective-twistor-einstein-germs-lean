module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_schwarzian_ricci_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_ray_to_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_clock_schwarzian
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_section_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_7_d78_projective_jet_and_root_v1`

Proves the four Appendix D.7–D.8 / Proposition 5.7 core clauses:
1. Root-free fractional-linear projective jet formula (`eq:gg-affine-projective-jet-formula`) over
   arbitrary commutative rings and analytic equivalence with zero Schwarzian over `ℂ`.
2. Compatible optical square root `σ_u = (∂_u τ)^{-1/2}`, companion `t = σ τ`, converse `τ = t/σ`,
   and D.9 Cauchy state / triangular transition matrix recovery.
3. Master D.7–D.8 geometric bridge on independent `CalibratedAffineTuple ι` (delegated to Cards 2a/2b).
4. Forward ray-to-affine realization (`𝔖_Λ → ℭ_Λ`) and Prop 8.1 comparison match (delegated to Card 2c).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

/-! ### Part 1: Root-Free Fractional-Linear Jet Formula & Scalar Schwarzian -/

private lemma d78_jet_algebra (R : Type) [CommRing R] (tau0 v0 d0 w : R) :
    (p57ProjectiveJetMatrix tau0 v0 d0).det = v0 ∧
    ∀ (uDen v0U : Rˣ), (uDen : R) = 1 - d0 * w → (v0U : R) = v0 →
      let tau : R := tau0 + v0 * w * (↑uDen⁻¹ : R)
      (v0 + d0 * (tau - tau0)) * (↑uDen : R) = v0 ∧
      (tau - tau0) * ((↑v0U⁻¹ : R) * (1 - d0 * w)) = w ∧
      (p57ProjectiveJetMatrix tau0 v0 d0).mulVec ![w, 1] = (1 - d0 * w) • ![tau, 1] := by
  refine ⟨?_, ?_⟩
  · simp only [p57ProjectiveJetMatrix, Matrix.det_fin_two_of]
    ring
  · intro uDen v0U hu hv
    dsimp only
    have hmul : (↑uDen⁻¹ : R) * (1 - d0 * w) = 1 := by
      rw [← hu]
      exact Units.inv_mul uDen
    have hmul' : (1 - d0 * w) * (↑uDen⁻¹ : R) = 1 := by
      rw [← hu]
      exact Units.mul_inv uDen
    have hv_inv : v0 * (↑v0U⁻¹ : R) = 1 := by
      rw [← hv]
      exact Units.mul_inv v0U
    refine ⟨?_, ?_, ?_⟩
    · rw [hu]
      calc (v0 + d0 * (tau0 + v0 * w * (↑uDen⁻¹ : R) - tau0)) * (1 - d0 * w)
          = v0 * (1 - d0 * w) + d0 * v0 * w * ((↑uDen⁻¹ : R) * (1 - d0 * w)) := by ring
        _ = v0 * (1 - d0 * w) + d0 * v0 * w * 1 := by rw [hmul]
        _ = v0 := by ring
    · calc (tau0 + v0 * w * (↑uDen⁻¹ : R) - tau0) * ((↑v0U⁻¹ : R) * (1 - d0 * w))
          = (v0 * (↑v0U⁻¹ : R)) * ((↑uDen⁻¹ : R) * (1 - d0 * w)) * w := by ring
        _ = 1 * 1 * w := by rw [hv_inv, hmul]
        _ = w := by ring
    · funext i
      fin_cases i
      · simp only [p57ProjectiveJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        calc (v0 - tau0 * d0) * w + tau0 * 1
            = (1 - d0 * w) * tau0 + v0 * w * 1 := by ring
          _ = (1 - d0 * w) * tau0 + v0 * w * ((1 - d0 * w) * (↑uDen⁻¹ : R)) := by rw [hmul']
          _ = (1 - d0 * w) * (tau0 + v0 * w * (↑uDen⁻¹ : R)) := by ring
      · simp only [p57ProjectiveJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        ring

private lemma d78_scalar_second_chain {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u) :
    iteratedDeriv 2 (f ∘ g) u =
      (deriv g u) ^ 2 * iteratedDeriv 2 f (g u) + iteratedDeriv 2 g u * deriv f (g u) := by
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 u] fun t => deriv g t * deriv f (g t) := by
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt hf.eventually_analyticAt] with t hgt hft
    have hc := deriv.scomp t hft.differentiableAt hgt.differentiableAt
    simpa only [smul_eq_mul] using hc
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h1.deriv_eq]
  have hd := hg.deriv.differentiableAt.hasDerivAt.mul
    (hf.deriv.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hdv : deriv (fun t => deriv g t * deriv f (g t)) u =
      deriv (deriv g) u * deriv f (g u) + deriv g u * (deriv (deriv f) (g u) * deriv g u) := hd.deriv
  rw [hdv]
  ring

private lemma d78_scalar_third_chain {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u) :
    iteratedDeriv 3 (f ∘ g) u =
      (deriv g u) ^ 3 * iteratedDeriv 3 f (g u) +
      3 * deriv g u * iteratedDeriv 2 g u * iteratedDeriv 2 f (g u) +
      iteratedDeriv 3 g u * deriv f (g u) := by
  have h2 : iteratedDeriv 2 (f ∘ g) =ᶠ[𝓝 u]
      fun t => (deriv g t) ^ 2 * iteratedDeriv 2 f (g t) + iteratedDeriv 2 g t * deriv f (g t) := by
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt hf.eventually_analyticAt] with t hgt hft
    exact d78_scalar_second_chain hft hgt
  rw [iteratedDeriv_succ, h2.deriv_eq]
  have hf2 : AnalyticAt ℂ (iteratedDeriv 2 f) (g u) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hf.deriv.deriv
  have hg2 : AnalyticAt ℂ (iteratedDeriv 2 g) u := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hg.deriv.deriv
  have hd1 := (hg.deriv.differentiableAt.hasDerivAt.pow 2).mul
    (hf2.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hd2 := hg2.differentiableAt.hasDerivAt.mul
    (hf.deriv.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hd := hd1.add hd2
  have hdv : deriv (fun t => deriv g t ^ 2 * iteratedDeriv 2 f (g t) + iteratedDeriv 2 g t * deriv f (g t)) u =
      ((2 : ℕ) * deriv g u ^ (2 - 1) * deriv (deriv g) u * iteratedDeriv 2 f (g u) +
        deriv g u ^ 2 * (deriv (iteratedDeriv 2 f) (g u) * deriv g u)) +
      (deriv (iteratedDeriv 2 g) u * deriv f (g u) +
        iteratedDeriv 2 g u * (deriv (deriv f) (g u) * deriv g u)) := hd.deriv
  rw [hdv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

private lemma d78_schwarzian_comp {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u)
    (hdf : deriv f (g u) ≠ 0) (hdg : deriv g u ≠ 0) :
    scalarSchwarzian (f ∘ g) u =
      (deriv g u) ^ 2 * scalarSchwarzian f (g u) + scalarSchwarzian g u := by
  have h1 : deriv (f ∘ g) u = deriv g u * deriv f (g u) := by
    simpa only [smul_eq_mul] using deriv.scomp u hf.differentiableAt hg.differentiableAt
  have h2 := d78_scalar_second_chain hf hg
  have h3 := d78_scalar_third_chain hf hg
  unfold scalarSchwarzian
  rw [h1, h2, h3]
  field_simp [hdf, hdg]
  ring

private lemma d78_schwarzian_congr {f g : ℂ → ℂ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    scalarSchwarzian f u = scalarSchwarzian g u := by
  unfold scalarSchwarzian
  rw [h.deriv_eq, h.iteratedDeriv_eq 2, h.iteratedDeriv_eq 3]

private lemma d78_p57ProjectiveJet_derivs (tau0 v0 d0 w0 w : ℂ) (hden : 1 - d0 * (w - w0) ≠ 0) :
    let F : ℂ → ℂ := fun t => p57ProjectiveJet tau0 v0 d0 (t - w0)
    AnalyticAt ℂ F w ∧
    deriv F w = v0 / (1 - d0 * (w - w0)) ^ 2 ∧
    iteratedDeriv 2 F w = 2 * v0 * d0 / (1 - d0 * (w - w0)) ^ 3 ∧
    iteratedDeriv 3 F w = 6 * v0 * d0 ^ 2 / (1 - d0 * (w - w0)) ^ 4 := by
  intro F
  have hDenAn : ∀ t, 1 - d0 * (t - w0) ≠ 0 → AnalyticAt ℂ (fun s => 1 - d0 * (s - w0)) t := fun t _ =>
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hFAn : AnalyticAt ℂ F w :=
    analyticAt_const.add ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (hDenAn w hden) hden)
  have hdenDeriv : ∀ t : ℂ, HasDerivAt (fun s => 1 - d0 * (s - w0)) (-d0) t := fun t => by
    have h1 : HasDerivAt (fun s => 1 - d0 * (s - w0)) (-(d0 * 1)) t :=
      (((hasDerivAt_id' t).sub_const w0).const_mul d0).const_sub (1 : ℂ)
    simpa only [mul_one] using h1
  have hD1 : ∀ t, 1 - d0 * (t - w0) ≠ 0 → deriv F t = v0 / (1 - d0 * (t - w0)) ^ 2 := by
    intro t ht
    have hnum : HasDerivAt (fun s => v0 * (s - w0)) v0 t := by
      have h1 : HasDerivAt (fun s => v0 * (s - w0)) (v0 * 1) t :=
        ((hasDerivAt_id' t).sub_const w0).const_mul v0
      simpa only [mul_one] using h1
    have hq := (hnum.div (hdenDeriv t) ht).const_add tau0
    have hdv : deriv F t = (v0 * (1 - d0 * (t - w0)) - v0 * (t - w0) * -d0) / (1 - d0 * (t - w0)) ^ 2 := hq.deriv
    rw [hdv]
    field_simp [ht]
    ring
  have hEvDen : ∀ᶠ t in 𝓝 w, 1 - d0 * (t - w0) ≠ 0 :=
    (hDenAn w hden).continuousAt.eventually_ne hden
  have hD2 : ∀ t, 1 - d0 * (t - w0) ≠ 0 →
      iteratedDeriv 2 F t = 2 * v0 * d0 / (1 - d0 * (t - w0)) ^ 3 := by
    intro t ht
    have hEv : deriv F =ᶠ[𝓝 t] fun s => v0 / (1 - d0 * (s - w0)) ^ 2 :=
      ((hDenAn t ht).continuousAt.eventually_ne ht).mono fun s hs => hD1 s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hEv.deriv_eq]
    have hpow := (hdenDeriv t).pow 2
    have hq := (hasDerivAt_const t v0).div hpow (pow_ne_zero 2 ht)
    have hdv : deriv (fun s => v0 / (1 - d0 * (s - w0)) ^ 2) t =
        (0 * (1 - d0 * (t - w0)) ^ 2 - v0 * ((2 : ℕ) * (1 - d0 * (t - w0)) ^ (2 - 1) * -d0)) /
          ((1 - d0 * (t - w0)) ^ 2) ^ 2 := hq.deriv
    rw [hdv]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [ht]
    ring
  have hD3 : iteratedDeriv 3 F w = 6 * v0 * d0 ^ 2 / (1 - d0 * (w - w0)) ^ 4 := by
    have hEv : iteratedDeriv 2 F =ᶠ[𝓝 w] fun s => 2 * v0 * d0 / (1 - d0 * (s - w0)) ^ 3 :=
      hEvDen.mono fun s hs => hD2 s hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2), hEv.deriv_eq]
    have hpow := (hdenDeriv w).pow 3
    have hq := (hasDerivAt_const w (2 * v0 * d0)).div hpow (pow_ne_zero 3 hden)
    have hdv : deriv (fun s => 2 * v0 * d0 / (1 - d0 * (s - w0)) ^ 3) w =
        (0 * (1 - d0 * (w - w0)) ^ 3 - 2 * v0 * d0 * ((3 : ℕ) * (1 - d0 * (w - w0)) ^ (3 - 1) * -d0)) /
          ((1 - d0 * (w - w0)) ^ 3) ^ 2 := hq.deriv
    rw [hdv]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hden]
    ring
  exact ⟨hFAn, hD1 w hden, hD2 w hden, hD3⟩

private lemma d78_p57ProjectiveJet_schwarzian (tau0 v0 d0 w0 w : ℂ) (hv0 : v0 ≠ 0)
    (hden : 1 - d0 * (w - w0) ≠ 0) :
    scalarSchwarzian (fun t => p57ProjectiveJet tau0 v0 d0 (t - w0)) w = 0 := by
  obtain ⟨_, h1, h2, h3⟩ := d78_p57ProjectiveJet_derivs tau0 v0 d0 w0 w hden
  unfold scalarSchwarzian
  rw [h1, h2, h3]
  field_simp [hv0, hden]
  ring

private lemma d78_linear_ode_unique_zero {r a : ℂ → ℂ} {w0 : ℂ}
    (hr : AnalyticAt ℂ r w0) (ha : AnalyticAt ℂ a w0) (hr0 : r w0 = 0)
    (hode : deriv r =ᶠ[𝓝 w0] fun w => a w * r w) :
    r =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
  have hall : ∀ n : ℕ, ∀ b : ℂ → ℂ, AnalyticAt ℂ b w0 →
      iteratedDeriv n (fun w => b w * r w) w0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro b _
      simp only [iteratedDeriv_zero, hr0, mul_zero]
    | succ n ih =>
      intro b hb
      have hderiv : deriv (fun w => b w * r w) =ᶠ[𝓝 w0]
          fun w => (deriv b w + b w * a w) * r w := by
        filter_upwards [hb.eventually_analyticAt, hr.eventually_analyticAt, hode] with w hbw hrw hw
        have hd := hbw.differentiableAt.hasDerivAt.mul hrw.differentiableAt.hasDerivAt
        have hdv : deriv (fun z => b z * r z) w = deriv b w * r w + b w * deriv r w := hd.deriv
        rw [hdv, hw]
        ring
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq n]
      exact ih (fun w => deriv b w + b w * a w) (hb.deriv.add (hb.mul ha))
  have hzero : ∀ n : ℕ, iteratedDeriv n r w0 = 0 := by
    intro n
    simpa only [one_mul] using hall n (fun _ => 1) analyticAt_const
  have hp := hr.hasFPowerSeriesAt
  have hq : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ))) w0 := by
    have h0 := (analyticAt_const (v := (0 : ℂ)) (x := w0)).hasFPowerSeriesAt
    have hcoeff : (fun n : ℕ => iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) w0 / (n.factorial : ℂ)) =
        fun _ => (0 : ℂ) := by
      funext n
      cases n with
      | zero => simp
      | succ m =>
        have hc : iteratedDeriv (m + 1) (fun _ : ℂ => (0 : ℂ)) w0 = 0 := by
          rw [iteratedDeriv_succ']
          have hz : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
          rw [hz]
          clear hz
          induction m with
          | zero => simp
          | succ k ihk =>
            rw [iteratedDeriv_succ']
            have hz2 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
            rw [hz2]
            exact ihk
        rw [hc, zero_div]
    rwa [← hcoeff]
  have hpeq : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n r w0 / (n.factorial : ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ)) := by
    congr 1; funext n; rw [hzero n, zero_div]
  rw [hpeq] at hp
  filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with y hyr hy0
  exact hyr.unique hy0

private lemma d78_const_of_deriv_zero {f : ℂ → ℂ} {w0 : ℂ}
    (hf : AnalyticAt ℂ f w0) (hder : deriv f =ᶠ[𝓝 w0] fun _ => (0 : ℂ)) :
    f =ᶠ[𝓝 w0] fun _ => f w0 := by
  have hr : AnalyticAt ℂ (fun w => f w - f w0) w0 := hf.sub analyticAt_const
  have hode : deriv (fun w => f w - f w0) =ᶠ[𝓝 w0] fun w => (0 : ℂ) * (f w - f w0) := by
    filter_upwards [hf.eventually_analyticAt, hder] with w hfw hw
    have hd := hfw.differentiableAt.hasDerivAt.sub_const (f w0)
    have hdv : deriv (fun z => f z - f w0) w = deriv f w := hd.deriv
    rw [hdv, hw, zero_mul]
  have hz := d78_linear_ode_unique_zero hr analyticAt_const (sub_self _) hode
  exact hz.mono fun w hw => sub_eq_zero.mp hw

private lemma d78_zero_schwarzian_iff_jet (tau : ℂ → ℂ) (w0 : ℂ)
    (htau : AnalyticAt ℂ tau w0) (hv0 : deriv tau w0 ≠ 0) :
    let v0 := deriv tau w0
    let d0 := iteratedDeriv 2 tau w0 / (2 * v0)
    ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) ↔
      (∀ᶠ w in 𝓝 w0, 1 - d0 * (w - w0) ≠ 0 ∧ tau w = p57ProjectiveJet (tau w0) v0 d0 (w - w0))) ∧
    ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) →
      (∀ᶠ w in 𝓝 w0, v0 + d0 * (tau w - tau w0) ≠ 0 ∧
        p57ProjectiveJetInv (tau w0) v0 d0 (tau w) = w - w0) ∧
      (∀ᶠ t in 𝓝 (tau w0), v0 + d0 * (t - tau w0) ≠ 0 ∧
        p57ProjectiveJet (tau w0) v0 d0 (p57ProjectiveJetInv (tau w0) v0 d0 t) = t)) := by
  intro v0 d0
  have hiff : (∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) ↔
      (∀ᶠ w in 𝓝 w0, 1 - d0 * (w - w0) ≠ 0 ∧ tau w = p57ProjectiveJet (tau w0) v0 d0 (w - w0)) := by
    constructor
    · intro hS
      let v : ℂ → ℂ := deriv tau
      let h : ℂ → ℂ := fun w => deriv v w / v w
      let den : ℂ → ℂ := fun w => 1 - d0 * (w - w0)
      let h0 : ℂ → ℂ := fun w => 2 * d0 / den w
      let r : ℂ → ℂ := fun w => h w - h0 w
      have hvAn : AnalyticAt ℂ v w0 := htau.deriv
      have hden0 : den w0 = 1 := by simp [den]
      have hdenAn : AnalyticAt ℂ den w0 :=
        analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      have hhAn : AnalyticAt ℂ h w0 := hvAn.deriv.div hvAn hv0
      have hh0An : AnalyticAt ℂ h0 w0 := analyticAt_const.div hdenAn (by rw [hden0]; exact one_ne_zero)
      have hrAn : AnalyticAt ℂ r w0 := hhAn.sub hh0An
      have hr0 : r w0 = 0 := by
        simp only [r, h, h0, den, v, d0, v0, sub_self, mul_zero, sub_zero, div_one]
        rw [show iteratedDeriv 2 tau w0 = deriv (deriv tau) w0 by
          simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
        field_simp [hv0]
        ring
      have hdenDeriv : ∀ w : ℂ, HasDerivAt den (-d0) w := fun w => by
        have h1 : HasDerivAt den (-(d0 * 1)) w :=
          (((hasDerivAt_id' w).sub_const w0).const_mul d0).const_sub (1 : ℂ)
        simpa only [mul_one] using h1
      have hode : deriv r =ᶠ[𝓝 w0] fun w => ((1 / 2 : ℂ) * (h w + h0 w)) * r w := by
        filter_upwards [hvAn.eventually_analyticAt, hvAn.continuousAt.eventually_ne hv0,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hS] with w hvw hvn hdn hSw
        have hdh : deriv h w = (1 / 2 : ℂ) * h w ^ 2 := by
          have hd := hvw.deriv.differentiableAt.hasDerivAt.div hvw.differentiableAt.hasDerivAt hvn
          have hdv : deriv h w = (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2 := hd.deriv
          rw [hdv]
          have hSw' : deriv (deriv v) w / v w = (3 / 2 : ℂ) * (deriv v w / v w) ^ 2 := by
            unfold scalarSchwarzian at hSw
            simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hSw
            exact sub_eq_zero.mp hSw
          change (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2 = (1 / 2 : ℂ) * (deriv v w / v w) ^ 2
          calc (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2
              = deriv (deriv v) w / v w - (deriv v w / v w) ^ 2 := by field_simp [hvn]
            _ = (3 / 2 : ℂ) * (deriv v w / v w) ^ 2 - (deriv v w / v w) ^ 2 := by rw [hSw']
            _ = (1 / 2 : ℂ) * (deriv v w / v w) ^ 2 := by ring
        have hdh0 : deriv h0 w = (1 / 2 : ℂ) * h0 w ^ 2 := by
          have hd := (hasDerivAt_const w (2 * d0)).div (hdenDeriv w) hdn
          have hdv : deriv h0 w = (0 * den w - 2 * d0 * -d0) / den w ^ 2 := hd.deriv
          rw [hdv]
          simp only [h0]
          field_simp [hdn]
          ring
        have hda1 : DifferentiableAt ℂ h w := hvw.deriv.differentiableAt.div hvw.differentiableAt hvn
        have hda2 : DifferentiableAt ℂ h0 w :=
          (differentiableAt_const _).div (hdenDeriv w).differentiableAt hdn
        have hdr : deriv r w = deriv h w - deriv h0 w := (hda1.hasDerivAt.sub hda2.hasDerivAt).deriv
        rw [hdr, hdh, hdh0]
        simp only [r]
        ring
      have hrZero : r =ᶠ[𝓝 w0] fun _ => (0 : ℂ) :=
        d78_linear_ode_unique_zero hrAn (analyticAt_const.mul (hhAn.add hh0An)) hr0 hode
      have hConstDeriv : deriv (fun w => den w ^ 2 * v w) =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
        filter_upwards [hvAn.eventually_analyticAt, hvAn.continuousAt.eventually_ne hv0,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hrZero] with w hvw hvn hdn hrw
        have hheq : deriv v w / v w = 2 * d0 / den w := sub_eq_zero.mp hrw
        have hdv : deriv v w = 2 * d0 * v w / den w := by
          field_simp [hvn, hdn] at hheq ⊢
          linear_combination hheq
        have hd := ((hdenDeriv w).pow 2).mul hvw.differentiableAt.hasDerivAt
        have hder : deriv (fun z => den z ^ 2 * v z) w =
            ((2 : ℕ) * den w ^ (2 - 1) * -d0) * v w + den w ^ 2 * deriv v w := hd.deriv
        rw [hder, hdv]
        simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
        field_simp [hdn]
        ring
      have hProdConst : (fun w => den w ^ 2 * v w) =ᶠ[𝓝 w0] fun _ => v0 :=
        (d78_const_of_deriv_zero ((hdenAn.pow 2).mul hvAn) hConstDeriv).mono fun w hw => by
          simpa only [Pi.mul_apply, Pi.pow_apply, hden0, one_pow, one_mul, v, v0] using hw
      let F : ℂ → ℂ := fun w => p57ProjectiveJet (tau w0) v0 d0 (w - w0)
      have hFAn : AnalyticAt ℂ F w0 := (d78_p57ProjectiveJet_derivs (tau w0) v0 d0 w0 w0
        (by rw [sub_self, mul_zero, sub_zero]; exact one_ne_zero)).1
      have hDiffDeriv : deriv (fun w => tau w - F w) =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
        filter_upwards [htau.eventually_analyticAt, hFAn.eventually_analyticAt,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hProdConst]
          with w htw hFw hdn hpw
        have hF1 := (d78_p57ProjectiveJet_derivs (tau w0) v0 d0 w0 w hdn).2.1
        have hd := htw.differentiableAt.hasDerivAt.sub hFw.differentiableAt.hasDerivAt
        have hder : deriv (fun z => tau z - F z) w = deriv tau w - deriv F w := hd.deriv
        rw [hder, hF1]
        have hvw : deriv tau w = v0 / den w ^ 2 := by
          field_simp [hdn]
          rw [mul_comm]; exact hpw
        rw [hvw, sub_self]
      have hDiffConst := d78_const_of_deriv_zero (htau.sub hFAn) hDiffDeriv
      have hF0 : F w0 = tau w0 := by simp [F, p57ProjectiveJet]
      filter_upwards [hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero),
        hDiffConst] with w hdn hdw
      refine ⟨hdn, ?_⟩
      have hsub : tau w - F w = 0 := by simpa only [Pi.sub_apply, hF0, sub_self] using hdw
      exact sub_eq_zero.mp hsub
    · intro hJet
      filter_upwards [hJet.eventually_nhds] with w hw
      have hden : 1 - d0 * (w - w0) ≠ 0 := hw.self_of_nhds.1
      have heq : tau =ᶠ[𝓝 w] fun t => p57ProjectiveJet (tau w0) v0 d0 (t - w0) :=
        hw.mono fun t ht => ht.2
      rw [d78_schwarzian_congr heq]
      exact d78_p57ProjectiveJet_schwarzian (tau w0) v0 d0 w0 w hv0 hden
  refine ⟨hiff, fun hS => ?_⟩
  have hJet := hiff.mp hS
  have h1 : ∀ᶠ w in 𝓝 w0, v0 + d0 * (tau w - tau w0) ≠ 0 ∧
      p57ProjectiveJetInv (tau w0) v0 d0 (tau w) = w - w0 := by
    filter_upwards [hJet] with w ⟨hden, htw⟩
    have hval : v0 + d0 * (tau w - tau w0) = v0 / (1 - d0 * (w - w0)) := by
      rw [htw]; unfold p57ProjectiveJet; field_simp [hden]; ring
    have hne : v0 + d0 * (tau w - tau w0) ≠ 0 := by
      rw [hval]; exact div_ne_zero hv0 hden
    refine ⟨hne, ?_⟩
    unfold p57ProjectiveJetInv
    rw [hval, htw]
    unfold p57ProjectiveJet
    rw [add_sub_cancel_left, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hv0]
  have h2 : ∀ᶠ t in 𝓝 (tau w0), v0 + d0 * (t - tau w0) ≠ 0 ∧
      p57ProjectiveJet (tau w0) v0 d0 (p57ProjectiveJetInv (tau w0) v0 d0 t) = t := by
    have hcont : ContinuousAt (fun t : ℂ => v0 + d0 * (t - tau w0)) (tau w0) :=
      continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hne0 : v0 + d0 * (tau w0 - tau w0) ≠ 0 := by simpa only [sub_self, mul_zero, add_zero] using hv0
    filter_upwards [hcont.eventually_ne hne0] with t ht
    refine ⟨ht, ?_⟩
    unfold p57ProjectiveJet p57ProjectiveJetInv
    have hden' : 1 - d0 * ((t - tau w0) / (v0 + d0 * (t - tau w0))) =
        v0 / (v0 + d0 * (t - tau w0)) := by
      field_simp [ht]; ring
    rw [hden', ← mul_div_assoc, div_div_div_cancel_right₀ ht, mul_div_cancel_left₀ _ hv0, add_sub_cancel]
  exact ⟨h1, h2⟩

private lemma d78_local_inv_1d (hOsg : T_holo_osgood) {w : ℂ → ℂ} {u0 : ℂ}
    (hw : AnalyticAt ℂ w u0) (hdw : deriv w u0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (w u0) ∧ g (w u0) = u0 ∧
      (∀ᶠ u in 𝓝 u0, g (w u) = u) ∧ (∀ᶠ t in 𝓝 (w u0), w (g t) = t) := by
  let L : ℂ →L[ℂ] ℂ := deriv w u0 • ContinuousLinearMap.id ℂ ℂ
  have hinj : Function.Injective L := by
    intro a b hab
    change deriv w u0 * a = deriv w u0 * b at hab
    exact mul_left_cancel₀ hdw hab
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hinj
  let el : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur)
  have hdf : HasFDerivAt w (el : ℂ →L[ℂ] ℂ) u0 := by
    convert hw.differentiableAt.hasDerivAt.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro z
    simp [el, L, mul_comm]
  have hcd : ContDiffAt ℂ 1 w u0 := hw.contDiffAt
  have ht := hcd.hasStrictFDerivAt' hdf (by decide)
  let e := ht.toOpenPartialHomeomorph w
  have hsrc : u0 ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have htgt : w u0 ∈ e.target := e.map_source hsrc
  have hlu : e.symm (w u0) = u0 := e.left_inv hsrc
  have hsymm_cd : ContDiffAt ℂ 1 e.symm (w u0) := by
    apply e.contDiffAt_symm (f₀' := el) htgt
    · rw [hlu]; exact hdf
    · rw [hlu]; exact hcd
  have hsymm_ev : ∀ᶠ t in 𝓝 (w u0), DifferentiableAt ℂ e.symm t :=
    (hsymm_cd.eventually (by simp)).mono fun t ht' => ht'.differentiableAt (by simp)
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hsymm_ev
  have hsymm_an : AnalyticAt ℂ e.symm (w u0) :=
    hOsg ℂ U e.symm hUopen (fun t ht' => (hUsub ht').differentiableWithinAt) (w u0) hUmem
  refine ⟨e.symm, hsymm_an, hlu, ?_, ?_⟩
  · exact Filter.eventually_of_mem (e.open_source.mem_nhds hsrc) fun u hu => e.left_inv hu
  · exact Filter.eventually_of_mem (e.open_target.mem_nhds htgt) fun t ht' => e.right_inv ht'

private lemma d78_projective_ext_iff_schwarzian (hOsg : T_holo_osgood)
    (tau w kappa : ℂ → ℂ) (u0 : ℂ)
    (htau : AnalyticAt ℂ tau u0) (hw : AnalyticAt ℂ w u0) (_hkap : AnalyticAt ℂ kappa u0)
    (hdtau : deriv tau u0 ≠ 0) (hdw : deriv w u0 ≠ 0)
    (hSw : ∀ᶠ u in 𝓝 u0, scalarSchwarzian w u = 2 * kappa u) :
    IsProjectiveAffineExtension tau w u0 ↔ ∀ᶠ u in 𝓝 u0, scalarSchwarzian tau u = 2 * kappa u := by
  constructor
  · rintro ⟨tau0, v0, d0, hv0, hev⟩
    let F : ℂ → ℂ := fun t => p57ProjectiveJet tau0 v0 d0 (t - w u0)
    filter_upwards [hev.eventually_nhds, hw.eventually_analyticAt,
      hw.deriv.continuousAt.eventually_ne hdw, hSw] with u hevu hwu hdwu hSwu
    have hden : 1 - d0 * (w u - w u0) ≠ 0 := hevu.self_of_nhds.1
    have hEq : tau =ᶠ[𝓝 u] F ∘ w := hevu.mono fun t ht => ht.2
    obtain ⟨hFAn, hF1, _, _⟩ := d78_p57ProjectiveJet_derivs tau0 v0 d0 (w u0) (w u) hden
    have hF1ne : deriv F (w u) ≠ 0 := by rw [hF1]; exact div_ne_zero hv0 (pow_ne_zero 2 hden)
    rw [d78_schwarzian_congr hEq, d78_schwarzian_comp hFAn hwu hF1ne hdwu,
      d78_p57ProjectiveJet_schwarzian tau0 v0 d0 (w u0) (w u) hv0 hden, mul_zero, zero_add, hSwu]
  · intro hStau
    obtain ⟨g, hgAn, hg0, hgw, hwg⟩ := d78_local_inv_1d hOsg hw hdw
    let F : ℂ → ℂ := tau ∘ g
    have hFAn : AnalyticAt ℂ F (w u0) := htau.comp_of_eq hgAn hg0
    have hdg0 : deriv g (w u0) ≠ 0 := by
      have hwg' : (w ∘ g) =ᶠ[𝓝 (w u0)] id := hwg
      have hcomp : deriv (w ∘ g) (w u0) = 1 := by
        rw [hwg'.deriv_eq, deriv_id]
      have hdw_at : DifferentiableAt ℂ w (g (w u0)) := by
        rw [hg0]; exact hw.differentiableAt
      have h1 : deriv (w ∘ g) (w u0) = deriv w (g (w u0)) * deriv g (w u0) :=
        (hdw_at.hasDerivAt.comp (w u0) hgAn.differentiableAt.hasDerivAt).deriv
      intro hz
      rw [hz, mul_zero] at h1
      exact zero_ne_one (h1.symm.trans hcomp)
    have hdF0 : deriv F (w u0) ≠ 0 := by
      have hdtau_at : DifferentiableAt ℂ tau (g (w u0)) := by
        rw [hg0]; exact htau.differentiableAt
      have h1 : deriv F (w u0) = deriv tau (g (w u0)) * deriv g (w u0) :=
        (hdtau_at.hasDerivAt.comp (w u0) hgAn.differentiableAt.hasDerivAt).deriv
      rw [h1, hg0]
      exact mul_ne_zero hdtau hdg0
    have hFzero : ∀ᶠ t in 𝓝 (w u0), scalarSchwarzian F t = 0 := by
      have hT : Tendsto g (𝓝 (w u0)) (𝓝 u0) := by
        simpa only [hg0] using hgAn.continuousAt.tendsto
      filter_upwards [hwg.eventually_nhds, hT.eventually hgw.eventually_nhds,
        hT.eventually hStau, hT.eventually hSw, hT.eventually hw.eventually_analyticAt,
        hT.eventually (hw.deriv.continuousAt.eventually_ne hdw),
        hFAn.eventually_analyticAt, hFAn.deriv.continuousAt.eventually_ne hdF0]
        with t hwg_t hgw_t hSt_t hSw_t hwu_t hdw_t hFt_an hdFt_ne
      have heq_tau : tau =ᶠ[𝓝 (g t)] F ∘ w := hgw_t.mono fun u hu => by
        show tau u = tau (g (w u))
        rw [hu]
      have hcomp := d78_schwarzian_comp (f := F) (g := w) (u := g t)
        (by rw [hwg_t.self_of_nhds]; exact hFt_an) hwu_t
        (by rw [hwg_t.self_of_nhds]; exact hdFt_ne) hdw_t
      rw [← d78_schwarzian_congr heq_tau, hSt_t, hSw_t, hwg_t.self_of_nhds] at hcomp
      have hmul0 : (deriv w (g t)) ^ 2 * scalarSchwarzian F t = 0 := by
        linear_combination -hcomp
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hdw_t)
    have hJet := (d78_zero_schwarzian_iff_jet F (w u0) hFAn hdF0).1.mp hFzero
    refine ⟨F (w u0), deriv F (w u0), iteratedDeriv 2 F (w u0) / (2 * deriv F (w u0)), hdF0, ?_⟩
    filter_upwards [hgw, hw.continuousAt hJet] with u hgu hJu
    refine ⟨hJu.1, ?_⟩
    have hFu : F (w u) = tau u := by show tau (g (w u)) = tau u; rw [hgu]
    rw [← hFu]
    exact hJu.2

private lemma d78_optical_pair_schwarzian (hOsg : T_holo_osgood)
    (hClock : T_5_3_density_clock_schwarzian)
    (kappa y1 y2 : ℂ → ℂ) (D : Set ℂ) (u0 : ℂ) (hu0 : u0 ∈ D)
    (_hkap : AnalyticAt ℂ kappa u0)
    (hy1 : IsRayOpticalSolution kappa D y1) (hy2 : IsRayOpticalSolution kappa D y2)
    (hy1ne : y1 u0 ≠ 0) (hWne : y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0 ≠ 0) :
    let W0 := y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0
    let w := fun u => y2 u / y1 u
    AnalyticAt ℂ w u0 ∧ deriv w u0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 u0,
      y1 u * deriv y2 u - deriv y1 u * y2 u = W0 ∧
      deriv w u = W0 * (y1 u)⁻¹ ^ 2 ∧
      scalarSchwarzian w u = 2 * kappa u := by
  intro W0 w
  have hy1An : AnalyticAt ℂ y1 u0 := hOsg ℂ D y1 hy1.1 hy1.2.1 u0 hu0
  have hy2An : AnalyticAt ℂ y2 u0 := hOsg ℂ D y2 hy2.1 hy2.2.1 u0 hu0
  have hwAn : AnalyticAt ℂ w u0 := hy2An.div hy1An hy1ne
  let W : ℂ → ℂ := fun u => y1 u * deriv y2 u - deriv y1 u * y2 u
  have hWAn : AnalyticAt ℂ W u0 := (hy1An.mul hy2An.deriv).sub (hy1An.deriv.mul hy2An)
  have hWderiv : deriv W =ᶠ[𝓝 u0] fun _ => (0 : ℂ) := by
    filter_upwards [hy1.1.mem_nhds hu0, hy1An.eventually_analyticAt, hy2An.eventually_analyticAt]
      with u huD h1u h2u
    have hd1 := h1u.differentiableAt.hasDerivAt.mul h2u.deriv.differentiableAt.hasDerivAt
    have hd2 := h1u.deriv.differentiableAt.hasDerivAt.mul h2u.differentiableAt.hasDerivAt
    have hd := hd1.sub hd2
    have hdv : deriv W u = (deriv y1 u * deriv y2 u + y1 u * deriv (deriv y2) u) -
        (deriv (deriv y1) u * y2 u + deriv y1 u * deriv y2 u) := hd.deriv
    rw [hdv]
    have h1ode : deriv (deriv y1) u = -(kappa u * y1 u) := by
      have h := hy1.2.2 u huD
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      linear_combination h
    have h2ode : deriv (deriv y2) u = -(kappa u * y2 u) := by
      have h := hy2.2.2 u huD
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      linear_combination h
    rw [h1ode, h2ode]
    ring
  have hWconst : W =ᶠ[𝓝 u0] fun _ => W0 := d78_const_of_deriv_zero hWAn hWderiv
  have hdw_ev : deriv w =ᶠ[𝓝 u0] fun u => W0 * (y1 u)⁻¹ ^ 2 := by
    filter_upwards [hy1An.eventually_analyticAt, hy2An.eventually_analyticAt,
      hy1An.continuousAt.eventually_ne hy1ne, hWconst] with u h1u h2u h1ne hWu
    have hd := h2u.differentiableAt.hasDerivAt.div h1u.differentiableAt.hasDerivAt h1ne
    have hdv : deriv w u = (deriv y2 u * y1 u - y2 u * deriv y1 u) / y1 u ^ 2 := hd.deriv
    rw [hdv]
    have hnum : deriv y2 u * y1 u - y2 u * deriv y1 u = W0 := by
      calc deriv y2 u * y1 u - y2 u * deriv y1 u = W u := by simp only [W]; ring
        _ = W0 := hWu
    rw [hnum]
    field_simp [h1ne]
  have hdw0 : deriv w u0 ≠ 0 := by
    rw [hdw_ev.self_of_nhds]
    exact mul_ne_zero hWne (pow_ne_zero 2 (inv_ne_zero hy1ne))
  refine ⟨hwAn, hdw0, ?_⟩
  filter_upwards [hy1.1.mem_nhds hu0, hy1An.eventually_analyticAt,
    hy1An.continuousAt.eventually_ne hy1ne, hWconst, hdw_ev.eventually_nhds]
    with u huD h1u h1ne hWu hdwu
  refine ⟨hWu, hdwu.self_of_nhds, ?_⟩
  have hcl := hClock w y1 u W0 h1u h1ne hWne hdwu
  have h1ode : iteratedDeriv 2 y1 u = -(kappa u * y1 u) := by
    linear_combination hy1.2.2 u huD
  have hS : (1 / 2 : ℂ) * scalarSchwarzian w u = kappa u := by
    calc (1 / 2 : ℂ) * scalarSchwarzian w u
        = -iteratedDeriv 2 y1 u / y1 u := hcl
      _ = -(-(kappa u * y1 u)) / y1 u := by rw [h1ode]
      _ = kappa u := by field_simp [h1ne]
  linear_combination 2 * hS

/-! ### Part 2: Optical Square Root, Companion Solution, and D.9 Cauchy/Affine Matrices -/

private lemma d78_root_of_schwarzian
    (hClock : T_5_3_density_clock_schwarzian)
    (hRoot : T_d_1_marked_density_frame_comparison)
    (tau kappa : ℂ → ℂ) (u0 sigma0 : ℂ)
    (htau : AnalyticAt ℂ tau u0) (_hkap : AnalyticAt ℂ kappa u0)
    (hdtau : deriv tau u0 ≠ 0) (hs0 : sigma0 ≠ 0) (hsq0 : sigma0 ^ 2 * deriv tau u0 = 1)
    (hS : ∀ᶠ u in 𝓝 u0, scalarSchwarzian tau u = 2 * kappa u) :
    ∃ sigma : ℂ → ℂ, AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
      (∀ᶠ u in 𝓝 u0,
        sigma u ≠ 0 ∧ deriv tau u = (sigma u)⁻¹ ^ 2 ∧
        iteratedDeriv 2 sigma u / sigma u = -kappa u ∧
        iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
        iteratedDeriv 2 (fun s => sigma s * tau s) u + kappa u * (sigma u * tau u) = 0 ∧
        sigma u * deriv (fun s => sigma s * tau s) u - deriv sigma u * (sigma u * tau u) = 1) ∧
      ∀ s : ℂ → ℂ, ContinuousAt s u0 → s u0 = sigma0 →
        (∀ᶠ u in 𝓝 u0, s u ^ 2 * deriv tau u = 1) → s =ᶠ[𝓝 u0] sigma := by
  obtain ⟨sigma, hsigAn, hsig0, hsigEv, hsigUniq⟩ :=
    hRoot u0 (fun _ => (1 : ℂ)) (deriv tau) sigma0 analyticAt_const htau.deriv hdtau hs0 hsq0
  have hdtau_eq : deriv tau =ᶠ[𝓝 u0] fun u => (1 : ℂ) * (sigma u)⁻¹ ^ 2 := by
    filter_upwards [hsigEv] with u ⟨hsne, hsq⟩
    rw [one_mul, inv_pow]
    exact eq_inv_of_mul_eq_one_right hsq
  refine ⟨sigma, hsigAn, hsig0, ?_, hsigUniq⟩
  filter_upwards [hsigAn.eventually_analyticAt, htau.eventually_analyticAt,
    hsigEv, hdtau_eq.eventually_nhds, hS] with u hsu htu ⟨hsne, hsq⟩ hdtu hSu
  have hdt_val : deriv tau u = (sigma u)⁻¹ ^ 2 := by
    simpa only [one_mul] using hdtu.self_of_nhds
  have hcl := hClock tau sigma u 1 hsu hsne one_ne_zero hdtu
  have hquot : iteratedDeriv 2 sigma u / sigma u = -kappa u := by
    have h1 : -iteratedDeriv 2 sigma u / sigma u = kappa u := by
      calc -iteratedDeriv 2 sigma u / sigma u
          = (1 / 2 : ℂ) * scalarSchwarzian tau u := hcl.symm
        _ = (1 / 2 : ℂ) * (2 * kappa u) := by rw [hSu]
        _ = kappa u := by ring
    have h2 : -(iteratedDeriv 2 sigma u / sigma u) = kappa u := by
      simpa only [neg_div] using h1
    linear_combination -h2
  have hode : iteratedDeriv 2 sigma u + kappa u * sigma u = 0 := by
    field_simp [hsne] at hquot
    linear_combination hquot
  have hcomp_d1 : deriv (fun z => sigma z * tau z) =ᶠ[𝓝 u] fun s => deriv sigma s * tau s + (sigma s)⁻¹ := by
    filter_upwards [hsu.eventually_analyticAt, htu.eventually_analyticAt,
      hsu.continuousAt.eventually_ne hsne, hdtu] with s hss hts hssne hdts
    have hd := hss.differentiableAt.hasDerivAt.mul hts.differentiableAt.hasDerivAt
    have hdv : deriv (fun z => sigma z * tau z) s = deriv sigma s * tau s + sigma s * deriv tau s := hd.deriv
    rw [hdv, hdts]
    field_simp [hssne]
  have hW : sigma u * deriv (fun s => sigma s * tau s) u - deriv sigma u * (sigma u * tau u) = 1 := by
    rw [hcomp_d1.self_of_nhds]
    field_simp [hsne]
    ring
  have hcomp_d2 : iteratedDeriv 2 (fun s => sigma s * tau s) u + kappa u * (sigma u * tau u) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hcomp_d1.deriv_eq]
    have hd1 := hsu.deriv.differentiableAt.hasDerivAt.mul htu.differentiableAt.hasDerivAt
    have hd2 := hsu.differentiableAt.hasDerivAt.inv hsne
    have hd := hd1.add hd2
    have hdv : deriv (fun s => deriv sigma s * tau s + (sigma s)⁻¹) u =
        (deriv (deriv sigma) u * tau u + deriv sigma u * deriv tau u) + -(deriv sigma u) / sigma u ^ 2 := hd.deriv
    rw [hdv, hdt_val]
    have h2s : deriv (deriv sigma) u = -(kappa u * sigma u) := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hode
      linear_combination hode
    rw [h2s]
    field_simp [hsne]
    ring
  exact ⟨hsne, hdt_val, hquot, hode, hcomp_d2, hW⟩

private lemma d78_tau_of_root_pair
    (hClock : T_5_3_density_clock_schwarzian)
    (sigma t kappa : ℂ → ℂ) (u0 : ℂ)
    (hsig : AnalyticAt ℂ sigma u0) (ht : AnalyticAt ℂ t u0) (_hkap : AnalyticAt ℂ kappa u0)
    (hs0 : sigma u0 ≠ 0)
    (hpair : ∀ᶠ u in 𝓝 u0,
      iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
      iteratedDeriv 2 t u + kappa u * t u = 0 ∧
      sigma u * deriv t u - deriv sigma u * t u = 1) :
    let tau := fun u => t u / sigma u
    AnalyticAt ℂ tau u0 ∧
    ∀ᶠ u in 𝓝 u0, deriv tau u = (sigma u)⁻¹ ^ 2 ∧ deriv tau u ≠ 0 ∧
      scalarSchwarzian tau u = 2 * kappa u := by
  intro tau
  have htauAn : AnalyticAt ℂ tau u0 := ht.div hsig hs0
  have hdtau : deriv tau =ᶠ[𝓝 u0] fun u => (1 : ℂ) * (sigma u)⁻¹ ^ 2 := by
    filter_upwards [hsig.eventually_analyticAt, ht.eventually_analyticAt,
      hsig.continuousAt.eventually_ne hs0, hpair] with u hsu htu hsne ⟨_, _, hW⟩
    have hd := htu.differentiableAt.hasDerivAt.div hsu.differentiableAt.hasDerivAt hsne
    have hdv : deriv tau u = (deriv t u * sigma u - t u * deriv sigma u) / sigma u ^ 2 := hd.deriv
    rw [hdv]
    have hnum : deriv t u * sigma u - t u * deriv sigma u = 1 := by
      linear_combination hW
    rw [hnum]
    field_simp [hsne]
  refine ⟨htauAn, ?_⟩
  filter_upwards [hsig.eventually_analyticAt, hsig.continuousAt.eventually_ne hs0,
    hdtau.eventually_nhds, hpair] with u hsu hsne hdtu ⟨hode, _, _⟩
  have hval : deriv tau u = (sigma u)⁻¹ ^ 2 := by simpa only [one_mul] using hdtu.self_of_nhds
  refine ⟨hval, by rw [hval]; exact pow_ne_zero 2 (inv_ne_zero hsne), ?_⟩
  have hcl := hClock tau sigma u 1 hsu hsne one_ne_zero hdtu
  have h2 : iteratedDeriv 2 sigma u = -(kappa u * sigma u) := by linear_combination hode
  have hS : (1 / 2 : ℂ) * scalarSchwarzian tau u = kappa u := by
    calc (1 / 2 : ℂ) * scalarSchwarzian tau u
        = -iteratedDeriv 2 sigma u / sigma u := hcl
      _ = -(-(kappa u * sigma u)) / sigma u := by rw [h2]
      _ = kappa u := by field_simp [hsne]
  linear_combination 2 * hS

private lemma d78_d9_matrices
    (hMat : T_5_7_affine_transition_matrix)
    (hGerm : T_5_7_calibrated_section_germ)
    (Zi Zj : Type) [TopologicalSpace Zj] (o : Zj) (phi : Zj → Zi)
    (si : Zi → P57State ℂ) (sj : Zj → P57State ℂ)
    (B : Zj → P57Matrix ℂ) (c : Zj → ℂˣ) :
    let T := p57Adapt phi si sj B
    (∀ z : Zj,
      let Gi := p57Frame (si (phi z))
      let Gj := p57Frame (sj z)
      let r := p57Column (si (phi z)) - (B z).mulVec (p57Column (sj z))
      (Gi⁻¹).mulVec r = ![1, 0] - (T z).mulVec ![1, 0] ∧
      (Gi⁻¹).mulVec r = ![1 - T z 0 0, -T z 1 0] ∧
      ((B z).mulVec (p57Column (sj z)) = p57Column (si (phi z)) →
        (B z).det = (c z : ℂ) →
        let b := T z 0 1
        let a := p57Translation b (c z)
        T z = p57Triangle b (c z) ∧
        Gi * p57Triangle (-((c z : ℂ) * a)) (c z) * Gj⁻¹ = B z ∧
        ∀ tauI tauJ : ℂ, tauJ = b + (c z : ℂ) * tauI ↔ tauI = (↑(c z)⁻¹ : ℂ) * tauJ + a)) ∧
    (ContinuousAt (fun z => T z 0 0) o → T o 0 0 = 1 →
      (∀ᶠ z in 𝓝 o, (B z).det = (c z : ℂ) ∧ p57PreservesInfinity (T z) ∧
        p57HasCalibratedSlope (T z) (c z)) →
      ∀ᶠ z in 𝓝 o, T z 0 0 = 1 ∧ T z = p57Triangle (T z 0 1) (c z) ∧
        (B z).mulVec (p57Column (sj z)) = p57Column (si (phi z))) := by
  intro T
  refine ⟨fun z => ?_, hGerm Zi Zj o phi si sj B c⟩
  have hm := hMat ℂ Zi Zj phi si sj B z
  exact ⟨hm.2.2.2.1, hm.2.2.2.2.1, fun hsec hdet => hm.2.2.2.2.2 (c z) hsec hdet⟩

/-! ### Part 3: Master D.7–D.8 Geometric Bridge (delegated to Cards 2a and 2b) -/

private lemma d78_part3_bridge
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSchwRic : T_5_7_d78_schwarzian_ricci_einstein_v1) :
    (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 →
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
      (C.a = (fun _ _ _ => 0) → ∀ Λ : ℂ, ¬ IsCalibratedAffineObject Λ C)) ∧
    (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u) →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric) ∧
      (∀ g1 g2 : MetricField, CalibratedAffineRecovers C g1 → CalibratedAffineRecovers C g2 →
        g1 =ᶠ[𝓝 (0 : MPt)] g2) ∧
      ∀ g : MetricField, CalibratedAffineRecovers C g →
        ∃ W ∈ 𝓝 (0 : MPt),
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (D : Set ℂ) (u0 : ℂ),
            IsOpen D → u0 ∈ D → gamma u0 ∈ W →
            DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
            (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
              atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            (∀ u ∈ D, tauRay u = tauRay u0 + (u - u0)) →
            metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
            HasDerivAt (deriv gamma)
              (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0) ∧
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            ∀ u0 ∈ D, gamma u0 ∈ W →
              AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
              scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 =
                -metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
                  (gamma u0))) (deriv gamma u0) (deriv gamma u0)) ∧
          (∀ x ∈ W, ∀ k : MPt, k ≠ 0 → metricPair (g x) k k = 0 →
            ∃ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ) (lam : ℂ),
              lam ≠ 0 ∧ (0 : ℂ) ∈ D ∧ gamma 0 = x ∧ deriv gamma 0 = lam • k ∧
              IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr)) ∧
    (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ IsMarkedEinsteinGerm Λ g) ∧
      ∀ g : MetricField, CalibratedAffineRecovers C g → IsMarkedEinsteinGerm Λ g) := by
  refine ⟨hBridge.1, ?_, hSchwRic.2⟩
  intro ι C hInc hTor hLift hMark0
  obtain ⟨⟨g0, hg0Rec, hg0At0⟩, hUniq⟩ := hBridge.2.2.1 ι C hInc hTor hLift hMark0
  refine ⟨⟨g0, hg0Rec, hg0At0⟩, hUniq, fun g hRec => ?_⟩
  have hgAt0 : g 0 = FixedTangent.metric := (hUniq g g0 hRec hg0Rec).self_of_nhds.trans hg0At0
  have hGeoEv := hBridge.2.2.2 ι C hInc hLift g hRec
  obtain ⟨W2, hW2, hSR, hExTSG⟩ := hSchwRic.1 ι C hInc hLift g hRec hgAt0
  obtain ⟨W1, hW1sub, hW1open, h0W1⟩ := mem_nhds_iff.mp hGeoEv
  refine ⟨W1 ∩ W2, Filter.inter_mem (hW1open.mem_nhds h0W1) hW2, ?_, ?_, ?_⟩
  · intro i zc ab1 ab2 gamma z D u0 hD hu0 hgu hgd hzd hIn tauRay hlin
    exact hW1sub hgu.1 i zc ab1 ab2 gamma z D u0 hD hu0 rfl hgd hzd hIn 1 one_ne_zero
      (fun u hu => by simpa only [one_mul] using hlin u hu)
  · intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay u0 hu0 hgu
    exact hSR i zc ab1 ab2 gamma z e f D Sgr hTSG u0 hu0 hgu.2
  · intro x hx k hk hnull
    exact hExTSG x hx.2 k hk hnull

theorem S_5_7_d78_projective_jet_and_root_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSR : T_5_7_d78_schwarzian_ricci_einstein_v1)
    (hRayAff : T_5_7_d78_ray_to_affine_v1)
    (hClock : T_5_3_density_clock_schwarzian)
    (hMat : T_5_7_affine_transition_matrix)
    (hGerm : T_5_7_calibrated_section_germ)
    (hD1 : T_d_1_marked_density_frame_comparison)
    (hOsg : T_holo_osgood) :
    T_5_7_d78_projective_jet_and_root_v1 :=
  ⟨⟨d78_jet_algebra, d78_zero_schwarzian_iff_jet, d78_projective_ext_iff_schwarzian hOsg,
    d78_optical_pair_schwarzian hOsg hClock⟩,
   ⟨d78_root_of_schwarzian hClock hD1, d78_tau_of_root_pair hClock, d78_d9_matrices hMat hGerm⟩,
   d78_part3_bridge hBridge hSR,
   hRayAff⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
