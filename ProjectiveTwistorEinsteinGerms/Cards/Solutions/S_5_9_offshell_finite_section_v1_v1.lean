module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_finite_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_at_selected_rehit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_residual_of_physical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_offshell_finite_section_v1` (Block I-B Card B5c)

Proves the approved v9 modulo-`ε^(N+1)` Cauchy section condition `IsFiniteStoredCauchySection N Y normalized`
for the `W`-free off-shell normalized ray tuple of B5b2:
1. Overlap persistence near `ε = 0`: `z ∈ O 0 i j → ∀ᶠ ε in 𝓝 0, z ∈ O ε i j` via flat `ε = 0`
   direction transfer, `T_4_2_sky_branch`, and `T_4_2_flow_reparam`.
2. Exact Wronskian variation-of-constants derivative for `det F = 1` 2×2 optical fundamental
   matrices: `(F⁻¹ *ᵥ ![σ, σ'])' = ![-(F 0 1) * (σ'' + κ σ), (F 0 0) * (σ'' + κ σ)]`.
3. Modulo-`ε^(N+1)` vanishing of the auxiliary optical ODE residual `σ'' + κ σ` on `ball 0 r_u`
   via `T_5_3_density_residual_of_physical_potential`, B5a Ricci potential identity + nullity,
   and `T_6_jet_multivariate_comp_congruent` applied to the off-shell Ricci congruence of B1.
4. Ball-constancy and scalar composition at `u = τ ε i j z` via `T_5_ft14_step_jet_calculus_v1`,
   combined with `T_5_3_density_at_selected_rehit`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-! ### Part 1: Basic algebraic, Ricci analyticity, and Wronskian helpers -/

private theorem b5c_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem b5c_sign_sq (i : K5Chart) : generationHilbertFrameSign i ^ 2 = 1 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem b5c_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hU : IsPreconnected U) {τ : ℂ} (hτ : τ ∈ U) :
    (F τ).det = 1 := by
  obtain ⟨hUo, h0, hF0, hd⟩ := h
  have e : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 :=
    funext fun s => Matrix.det_fin_two (F s)
  have hD : ∀ t ∈ U, HasDerivAt (fun s => (F s).det) 0 t := by
    intro t ht
    have key := ((hd t ht 0).1.mul (hd t ht 1).2).sub ((hd t ht 1).1.mul (hd t ht 0).2)
    rw [e]
    convert key using 1
    ring
  have hdiff : DifferentiableOn ℂ (fun s => (F s).det) U :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv fun s => (F s).det) 0 := fun t ht => (hD t ht).deriv
  have hc : (F τ).det = (F 0).det := hUo.is_const_of_deriv_eq_zero hU hdiff hzero hτ h0
  rw [hc, hF0, Matrix.det_one]

private theorem b5c_joint_ricci_analyticAt (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a b c' m) u := by
    intro a c' m
    unfold raisedCurvature
    apply ((MultiParameterNativeJets.analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (MultiParameterNativeJets.analyticAt_coordinatePartial (conn a c' m) b)).fun_add
    apply Finset.analyticAt_fun_sum
    intro n _
    exact ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n))
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul
  unfold CoordinateFields.curvature
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (reg d m).fun_mul (raised a c m)

/-- Exact Wronskian variation-of-constants vector for a 2×2 optical fundamental matrix. -/
private def b5c_wronskianVec (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ → ℂ) (u : ℂ) : Fin 2 → ℂ :=
  ![F u 1 1 * σ u - F u 0 1 * deriv σ u, -F u 1 0 * σ u + F u 0 0 * deriv σ u]

private theorem b5c_wronskian_props {U : Set ℂ} {κ σ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsOpticalFundamentalOn U κ F) (hUc : IsPreconnected U)
    (hσ : ∀ u ∈ U, AnalyticAt ℂ σ u) :
    b5c_wronskianVec F σ 0 = opticalCauchyJet σ 0 ∧
    (∀ u ∈ U, (F u).mulVec (b5c_wronskianVec F σ u) = opticalCauchyJet σ u) ∧
    (∀ u ∈ U,
      HasDerivAt (fun s => b5c_wronskianVec F σ s 0)
        (-(F u 0 1) * (iteratedDeriv 2 σ u + κ u * σ u)) u ∧
      HasDerivAt (fun s => b5c_wronskianVec F σ s 1)
        (F u 0 0 * (iteratedDeriv 2 σ u + κ u * σ u)) u) := by
  have hdet_all : ∀ u ∈ U, (F u).det = 1 := fun u hu => b5c_fundamental_det hF hUc hu
  obtain ⟨_, _, hF0, hFd⟩ := hF
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext q; fin_cases q <;> simp [b5c_wronskianVec, opticalCauchyJet, hF0]
  · have hdet : F u 0 0 * F u 1 1 - F u 0 1 * F u 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hdet_all u hu
    ext q; fin_cases q
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b5c_wronskianVec, opticalCauchyJet]
      linear_combination σ u * hdet
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b5c_wronskianVec, opticalCauchyJet]
      linear_combination deriv σ u * hdet
  · have hσ1 : HasDerivAt σ (deriv σ u) u := (hσ u hu).differentiableAt.hasDerivAt
    have hσ2 : HasDerivAt (deriv σ) (iteratedDeriv 2 σ u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hσ u hu).deriv.differentiableAt.hasDerivAt
    obtain ⟨h00, h10⟩ := hFd u hu 0
    obtain ⟨h01, h11⟩ := hFd u hu 1
    constructor
    · have h0 : HasDerivAt (fun s => F s 1 1 * σ s - F s 0 1 * deriv σ s)
          ((-(κ u * F u 0 1) * σ u + F u 1 1 * deriv σ u) -
            (F u 1 1 * deriv σ u + F u 0 1 * iteratedDeriv 2 σ u)) u :=
        (h11.mul hσ1).sub (h01.mul hσ2)
      show HasDerivAt (fun s => F s 1 1 * σ s - F s 0 1 * deriv σ s) _ u
      convert h0 using 1
      ring
    · have h1 : HasDerivAt (fun s => -F s 1 0 * σ s + F s 0 0 * deriv σ s)
          ((-(-(κ u * F u 0 0)) * σ u + -F u 1 0 * deriv σ u) +
            (F u 1 0 * deriv σ u + F u 0 0 * iteratedDeriv 2 σ u)) u :=
        (h10.neg.mul hσ1).add (h00.mul hσ2)
      show HasDerivAt (fun s => -F s 1 0 * σ s + F s 0 0 * deriv σ s) _ u
      convert h1 using 1
      ring

private theorem b5c_k5Tube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b5c_slice_analyticAt_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {f : ℂ → E → ℂ} (hf : componentAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 S
      (fun _ => f)) {x : E} (hx : x ∈ S) : AnalyticAt ℂ (fun ε : ℂ => f ε x) 0 :=
  (hf (0, 0, x) ⟨Set.mem_univ _, mem_closedBall_self le_rfl, hx⟩).comp
    (f := fun ε : ℂ => ((0 : GenerationParam 0), ε, x))
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))

/-! ### Part 2: Overlap persistence near `ε = 0` via `T_4_2_sky_branch` + `T_4_2_flow_reparam` -/

private theorem b5c_nullDir_scale (c₁ c₂ : Bool × Bool) (u₁ u₂ : ℂ)
    (h1 : c₁.1 ≠ c₂.1 → u₁ ≠ 0) (h2 : c₁.2 ≠ c₂.2 → u₂ ≠ 0) :
    let ζ₁ := if c₁.1 = c₂.1 then u₁ else u₁⁻¹
    let ζ₂ := if c₁.2 = c₂.2 then u₂ else u₂⁻¹
    let lam := (if c₁.1 = c₂.1 then (1 : ℂ) else u₁) * (if c₁.2 = c₂.2 then (1 : ℂ) else u₂)
    nullDir c₁ (u₁, u₂) = lam • nullDir c₂ (ζ₁, ζ₂) := by
  intro ζ₁ ζ₂ lam
  have hsp : ∀ (a b : Bool) (u : ℂ), (a ≠ b → u ≠ 0) → ∀ p : SpinIndex,
      p1Spinor a u p = (if a = b then (1 : ℂ) else u) * p1Spinor b (if a = b then u else u⁻¹) p := by
    intro a b u hne p
    cases a <;> cases b <;> fin_cases p <;> simp [p1Spinor, p1Hat]
    · exact (mul_inv_cancel₀ (hne (by decide))).symm
    · exact (mul_inv_cancel₀ (hne (by decide))).symm
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, lam, ζ₁, ζ₂]
  rw [hsp c₁.1 c₂.1 u₁ h1 p.1, hsp c₁.2 c₂.2 u₂ h2 p.2]
  ring

private theorem b5c_flat_dir_ratio (c₁ c₂ : Bool × Bool) (w w' : P9Pt) (s : ℂ)
    (heq : nullDir c₁ (w 3, w 4) = s • nullDir c₂ (w' 3, w' 4)) :
    (c₁.1 ≠ c₂.1 → w 3 ≠ 0 ∧ (w 3)⁻¹ = w' 3) ∧ (c₁.2 ≠ c₂.2 → w 4 ≠ 0 ∧ (w 4)⁻¹ = w' 4) := by
  have hAt : ∀ p : Index, nullDir c₁ (w 3, w 4) p = s * nullDir c₂ (w' 3, w' 4) p :=
    fun p => congrFun heq p
  have h00 := hAt (p1Hat c₂.1, p1Hat c₂.2)
  have h10 := hAt (p1Other c₂.1, p1Hat c₂.2)
  have h01 := hAt (p1Hat c₂.1, p1Other c₂.2)
  have hh1 : p1Spinor c₂.1 (w' 3) (p1Hat c₂.1) = 1 := by cases c₂.1 <;> simp [p1Spinor, p1Hat]
  have hh2 : p1Spinor c₂.2 (w' 4) (p1Hat c₂.2) = 1 := by cases c₂.2 <;> simp [p1Spinor, p1Hat]
  have ho1 : p1Spinor c₂.1 (w' 3) (p1Other c₂.1) = w' 3 := by
    cases c₂.1 <;> simp [p1Spinor, p1Hat, p1Other]
  have ho2 : p1Spinor c₂.2 (w' 4) (p1Other c₂.2) = w' 4 := by
    cases c₂.2 <;> simp [p1Spinor, p1Hat, p1Other]
  simp only [nullDir, hh1, hh2, ho1, ho2, mul_one, one_mul] at h00 h10 h01
  constructor
  · intro hne
    have hp1 : p1Spinor c₁.1 (w 3) (p1Hat c₂.1) = w 3 := by
      cases h1 : c₁.1 <;> cases h2 : c₂.1 <;> simp_all [p1Spinor, p1Hat]
    have hp2 : p1Spinor c₁.1 (w 3) (p1Other c₂.1) = 1 := by
      cases h1 : c₁.1 <;> cases h2 : c₂.1 <;> simp_all [p1Spinor, p1Hat, p1Other]
    rw [hp1] at h00; rw [hp2, one_mul] at h10
    have hmul : w 3 * w' 3 = 1 := by
      have hne2 : p1Spinor c₁.2 (w 4) (p1Hat c₂.2) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at h00
        rw [hz] at h10
        have h11 := hAt (p1Other c₂.1, p1Other c₂.2)
        have h00' : s = 0 := h00.symm
        simp only [nullDir, ho1, ho2, h00', zero_mul] at h11
        have hp2' : p1Spinor c₁.2 (w 4) (p1Other c₂.2) = 1 := by
          clear h00 h10 h01 h11 hAt heq
          cases h : c₁.2 <;> cases h' : c₂.2 <;> simp_all [p1Spinor, p1Hat, p1Other]
        rw [hp2, hp2', one_mul] at h11
        exact one_ne_zero h11
      have hmul' : p1Spinor c₁.2 (w 4) (p1Hat c₂.2) * (w 3 * w' 3) =
          p1Spinor c₁.2 (w 4) (p1Hat c₂.2) * 1 := by
        calc p1Spinor c₁.2 (w 4) (p1Hat c₂.2) * (w 3 * w' 3)
            = (w 3 * p1Spinor c₁.2 (w 4) (p1Hat c₂.2)) * w' 3 := by ring
          _ = s * w' 3 := by rw [h00]
          _ = p1Spinor c₁.2 (w 4) (p1Hat c₂.2) := h10.symm
          _ = p1Spinor c₁.2 (w 4) (p1Hat c₂.2) * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hne2 hmul'
    exact ⟨left_ne_zero_of_mul_eq_one hmul, inv_eq_of_mul_eq_one_right hmul⟩
  · intro hne
    have hp1 : p1Spinor c₁.2 (w 4) (p1Hat c₂.2) = w 4 := by
      cases h1 : c₁.2 <;> cases h2 : c₂.2 <;> simp_all [p1Spinor, p1Hat]
    have hp2 : p1Spinor c₁.2 (w 4) (p1Other c₂.2) = 1 := by
      cases h1 : c₁.2 <;> cases h2 : c₂.2 <;> simp_all [p1Spinor, p1Hat, p1Other]
    rw [hp1] at h00; rw [hp2, mul_one] at h01
    have hmul : w 4 * w' 4 = 1 := by
      have hne1 : p1Spinor c₁.1 (w 3) (p1Hat c₂.1) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at h00
        rw [hz] at h01
        have h11 := hAt (p1Other c₂.1, p1Other c₂.2)
        have h00' : s = 0 := h00.symm
        simp only [nullDir, ho1, ho2, h00', zero_mul] at h11
        have hp1' : p1Spinor c₁.1 (w 3) (p1Other c₂.1) = 1 := by
          clear h00 h10 h01 h11 hAt heq
          cases h : c₁.1 <;> cases h' : c₂.1 <;> simp_all [p1Spinor, p1Hat, p1Other]
        rw [hp1', hp2, one_mul] at h11
        exact one_ne_zero h11
      have hmul' : p1Spinor c₁.1 (w 3) (p1Hat c₂.1) * (w 4 * w' 4) =
          p1Spinor c₁.1 (w 3) (p1Hat c₂.1) * 1 := by
        calc p1Spinor c₁.1 (w 3) (p1Hat c₂.1) * (w 4 * w' 4)
            = (p1Spinor c₁.1 (w 3) (p1Hat c₂.1) * w 4) * w' 4 := by ring
          _ = s * w' 4 := by rw [h00]
          _ = p1Spinor c₁.1 (w 3) (p1Hat c₂.1) := h01.symm
          _ = p1Spinor c₁.1 (w 3) (p1Hat c₂.1) * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hne1 hmul'
    exact ⟨left_ne_zero_of_mul_eq_one hmul, inv_eq_of_mul_eq_one_right hmul⟩

private theorem b5c_sky_hit_gives_overlap
    (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates) (sbr : T_4_2_sky_branch)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit δ₁ : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (hδ₁R : δ₁ ≤ R_hit) (h18 : 18 * δ₁ < R_hit / 5) (h600 : 600 * δ₁ < T_hit)
    (c₁ c₂ : Bool × Bool) {w : P9Pt} (hw : w ∈ canonChart δ₁ c₁)
    (h3l : c₁.1 ≠ c₂.1 → 1 / 2 < ‖w 3‖) (h4l : c₁.2 ≠ c₂.2 → 1 / 2 < ‖w 4‖)
    (hζ1 : ‖if c₁.1 = c₂.1 then w 3 else (w 3)⁻¹‖ < 5 / 4)
    (hζ2 : ‖if c₁.2 = c₂.2 then w 4 else (w 4)⁻¹‖ < 5 / 4) :
    w ∈ hitOverlap F γ T_hit R_hit c₁ c₂ := by
  let ζ₁ : ℂ := if c₁.1 = c₂.1 then w 3 else (w 3)⁻¹
  let ζ₂ : ℂ := if c₁.2 = c₂.2 then w 4 else (w 4)⁻¹
  let lam : ℂ := (if c₁.1 = c₂.1 then (1 : ℂ) else w 3) * (if c₁.2 = c₂.2 then (1 : ℂ) else w 4)
  have h1ne : c₁.1 ≠ c₂.1 → w 3 ≠ 0 := fun h => norm_pos_iff.mp (by linarith [h3l h])
  have h2ne : c₁.2 ≠ c₂.2 → w 4 ≠ 0 := fun h => norm_pos_iff.mp (by linarith [h4l h])
  have hlam1 : 1 / 2 < ‖if c₁.1 = c₂.1 then (1 : ℂ) else w 3‖ := by
    split_ifs with h
    · rw [norm_one]; norm_num
    · exact h3l h
  have hlam2 : 1 / 2 < ‖if c₁.2 = c₂.2 then (1 : ℂ) else w 4‖ := by
    split_ifs with h
    · rw [norm_one]; norm_num
    · exact h4l h
  have hlam_gt : 1 / 4 < ‖lam‖ := by
    show 1 / 4 < ‖(if c₁.1 = c₂.1 then (1 : ℂ) else w 3) * (if c₁.2 = c₂.2 then (1 : ℂ) else w 4)‖
    rw [norm_mul]; nlinarith
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  set x : Point := hitBase c₁ w
  have hxδ : ‖x‖ < δ₁ := hw.1
  have hδ₁0 : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg x) hxδ
  have hx5 : ‖x‖ < R_hit / 5 := lt_trans hxδ (by linarith)
  have hxR : ‖x‖ < R_hit := lt_of_lt_of_le hxδ hδ₁R
  have hsky := (sbr g F γ ρ₀ R_hit 5 T_hit R_hit T_hit hflow hflow.1 le_rfl hflow.2.1 le_rfl).1
    x c₂ (ζ₁, ζ₂) hx5 hζ1 hζ2
  set w' := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).1
  set s_sky := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).2.1
  set τ_sky := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).2.2
  obtain ⟨hw', hs_sky, hτ_sky, hγ_hit, hγ_vel⟩ := hsky.1
  set k₀ : Point := (F x).mulVec (nullDir c₂ (ζ₁, ζ₂))
  have hk₀_K : ‖k₀‖ < 5 := hflow.2.2.2.2.2.2.2.1 c₂ x (ζ₁, ζ₂) hxR (by linarith) (by linarith)
  have hk_eq : canonDir F c₁ w = lam • k₀ := by
    show (F x).mulVec (nullDir c₁ (w 3, w 4)) = lam • (F x).mulVec (nullDir c₂ (ζ₁, ζ₂))
    rw [b5c_nullDir_scale c₁ c₂ (w 3) (w 4) h1ne h2ne, Matrix.mulVec_smul]
  have hk_K : ‖lam • k₀‖ < 5 := by
    rw [← hk_eq]; exact hflow.2.2.2.2.2.2.2.1 c₁ x (hitDir w) hxR hw.2.1 hw.2.2
  -- Bound ‖τ_sky‖ < 2 * δ₁ via velocity lower bound at hit coordinate ν
  let ν : Index := (p1Hat c₂.1, p1Hat c₂.2)
  have hnd_le : ∀ b : Index, ‖nullDir c₂ (ζ₁, ζ₂) b‖ ≤ 25 / 16 := fun b => by
    show ‖p1Spinor c₂.1 ζ₁ b.1 * p1Spinor c₂.2 ζ₂ b.2‖ ≤ 25 / 16
    have hs1 : ‖p1Spinor c₂.1 ζ₁ b.1‖ ≤ 5 / 4 := by
      unfold p1Spinor; split_ifs
      · rw [norm_one]; norm_num
      · exact hζ1.le
    have hs2 : ‖p1Spinor c₂.2 ζ₂ b.2‖ ≤ 5 / 4 := by
      unfold p1Spinor; split_ifs
      · rw [norm_one]; norm_num
      · exact hζ2.le
    rw [norm_mul]; exact (mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hnd_ν : nullDir c₂ (ζ₁, ζ₂) ν = 1 := by
    cases c₂.1 <;> cases c₂.2 <;> simp [ν, nullDir, p1Spinor, p1Hat]
  have hF_bd := hflow.2.2.2.2.2.2.2.2.2.2.1 x hxR
  have hk₀_ν : 15 / 16 ≤ ‖k₀ ν‖ := by
    have hdiff : ‖k₀ ν - 1‖ ≤ 1 / 16 := by
      have hm : k₀ ν - 1 = ∑ b : Index, (F x ν b - (1 : Matrix Index Index ℂ) ν b) *
          nullDir c₂ (ζ₁, ζ₂) b := by
        have h1 : (1 : ℂ) = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * nullDir c₂ (ζ₁, ζ₂) b := by
          rw [← hnd_ν]; exact (congrFun (Matrix.one_mulVec (nullDir c₂ (ζ₁, ζ₂))) ν).symm
        show ∑ b : Index, F x ν b * nullDir c₂ (ζ₁, ζ₂) b - 1 = _
        rw [h1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hm]
      calc ‖∑ b : Index, (F x ν b - (1 : Matrix Index Index ℂ) ν b) * nullDir c₂ (ζ₁, ζ₂) b‖
          ≤ ∑ b : Index, ‖(F x ν b - (1 : Matrix Index Index ℂ) ν b) * nullDir c₂ (ζ₁, ζ₂) b‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * (25 / 16)) := Finset.sum_le_sum fun b _ => by
            rw [norm_mul]; exact mul_le_mul (hF_bd ν b).1 (hnd_le b) (norm_nonneg _) (by norm_num)
        _ = 1 / 16 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have h4 : Fintype.card Index = 4 := by decide
            rw [h4]; norm_num
    have hsub := norm_sub_norm_le (1 : ℂ) (k₀ ν)
    rw [norm_sub_rev, norm_one] at hsub
    linarith
  have hrem := (est g F γ ρ₀ R_hit 5 T_hit hflow).2.1 x k₀ τ_sky hxR hk₀_K hτ_sky
  have hγ_ν : γ x k₀ τ_sky ν = 0 := by rw [hγ_hit]; simp [hitBase, ν]
  have hτ_le : ‖τ_sky‖ < 2 * δ₁ := by
    have hrem_ν : ‖-x ν - τ_sky * k₀ ν‖ ≤ ‖τ_sky‖ / 100 := by
      have h1 := (norm_le_pi_norm (γ x k₀ τ_sky - x - τ_sky • k₀) ν).trans hrem
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hγ_ν, zero_sub] using h1
    have htri := norm_sub_norm_le (τ_sky * k₀ ν) (-x ν)
    rw [norm_sub_rev, norm_neg, norm_mul] at htri
    have hxν : ‖x ν‖ < δ₁ := (norm_le_pi_norm x ν).trans_lt hxδ
    have hmul : ‖τ_sky‖ * (15 / 16) ≤ ‖τ_sky‖ * ‖k₀ ν‖ :=
      mul_le_mul_of_nonneg_left hk₀_ν (norm_nonneg τ_sky)
    nlinarith
  have hτ_div : ‖τ_sky / lam‖ < T_hit := by
    rw [norm_div]
    have h1 : ‖τ_sky‖ / ‖lam‖ < 8 * δ₁ := by
      rw [div_lt_iff₀ (by linarith : 0 < ‖lam‖)]; nlinarith
    linarith
  -- Apply T_4_2_flow_reparam at τ = 0, a = lam, t = τ_sky / lam
  have hinit := hflow.2.2.2.2.2.2.1.2 x k₀ hxR hk₀_K
  have hrep := reparam g γ ρ₀ R_hit 5 T_hit
    (fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩)
    hflow.2.2.2.2.2.2.1 hflow.2.2.2.2.2.2.2.2.1
    x k₀ 0 lam hxR hk₀_K (by rw [norm_zero]; linarith [hflow.1, hflow.2.1])
    (by rw [hinit.1]; exact hxR) (by rw [hinit.2.1]; exact hk_K)
    (τ_sky / lam) hτ_div (by rw [zero_add, mul_div_cancel₀ _ hlam_ne]; exact hτ_sky)
  rw [hinit.1, hinit.2.1, zero_add, mul_div_cancel₀ _ hlam_ne] at hrep
  refine ⟨⟨hxR, hw.2.1, hw.2.2⟩, w', hw', lam * s_sky, τ_sky / lam, hτ_div, ?_, ?_⟩
  · rw [hk_eq, hrep.1, hγ_hit]
  · rw [hk_eq, hrep.2, hγ_vel, smul_smul]

/-! ### Part 3: Main assembly (`S_5_9_offshell_finite_section_v1_v1`) -/

/-- Proof of `T_5_9_offshell_finite_section_v1` (Block I-B Card B5c). -/
theorem S_5_9_offshell_finite_section_v1_v1
    (reparam : T_4_2_flow_reparam)
    (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique)
    (sbr : T_4_2_sky_branch)
    (rehit : T_5_3_density_at_selected_rehit)
    (resPot : T_5_3_density_residual_of_physical_potential)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_offshell_finite_section_v1 := by
  intro P present N Λ η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η m ρ ρX ρ_jac r_ode ρE
    g F γ E4 dens M Y_j Z_j F_0 Y_base
    hη_5b hR_hit h3RT hRρ₀ hδ hRd hr haff hm hδ₁ hR₁1 hR₁65 hη0 hη1
    hρE hρ_jac hρ_jacT hr_ode hr_ode2 hρ_eq hρX_eq hρX_jac h300
    hδ₁R h18R h600T h5084E hcanonR hcanonδ
    hgA hRicCong hF0 hγ0 hFA hγA hHitAt hE4A hdensA hMjacA hF0A
    D X τ Fu cu Y O₀ φ₀ c₀ Q₀ normalized η_phys Φ_phys M_jac
    hYAn hPhysAll hThk hEvEq hOv hPtAll i j z hz0 q
  have hρX0 : 0 < ρX := by linarith
  have hT_hit : 0 < T_hit := by linarith
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hcore : z ∈ launchOverlapCore δ Rd η i j := (hPtAll 0 h0b).2.1 i j hz0
  have hzTube : z ∈ k5Tube δ Rd := hcore.1
  have hzThk : z ∈ thickening m (k5Tube δ Rd) := self_subset_thickening hm _ hzTube
  have hzOvThk : z ∈ thickening m (launchOverlapCore δ Rd η i j) := self_subset_thickening hm _ hcore
  -- Analyticity of ε ↦ storedMoser/moserMultiplier/storedPoint/hitTime/optical/cauchy at ε = 0
  have hM_an0 : AnalyticAt ℂ (fun ε => M i (ε, z)) 0 := by
    have h1 : AnalyticAt ℂ (fun ε => storedMoser (Y ε) i false z) 0 :=
      AnalyticAt.pi fun s => by
        have h := hYAn (.moser i false s); dsimp only [StoredRayAnalyticOn] at h
        exact b5c_slice_analyticAt_zero h hzThk
    exact h1.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0b) fun ε hε =>
      (hThk ε hε i z hzThk).1)
  have hsp_an0 : AnalyticAt ℂ (fun ε => storedPoint (Y_base ε) i j z) 0 :=
    AnalyticAt.pi fun s => by
      have h := hYAn (.contact i j s); dsimp only [StoredRayAnalyticOn] at h
      exact b5c_slice_analyticAt_zero h hzOvThk
  have hai_an0 : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i z) 0 :=
    analyticAt_const.mul (by
      have h := hYAn (.moserMultiplier i false); dsimp only [StoredRayAnalyticOn] at h
      exact b5c_slice_analyticAt_zero h hzThk)
  have hτ_an0 : AnalyticAt ℂ (fun ε => τ ε i j z) 0 := by
    have h := hYAn (.hitTime i j); dsimp only [StoredRayAnalyticOn] at h
    exact b5c_slice_analyticAt_zero h hzOvThk
  have hOpt_an0 : ∀ a' b', AnalyticAt ℂ (fun ε => storedOptical (Y ε) i j false z a' b') 0 :=
    fun a' b' => by
      have h := hYAn (.optical i j false a' b'); dsimp only [StoredRayAnalyticOn] at h
      exact b5c_slice_analyticAt_zero h hzOvThk
  have hCau_an0 : ∀ r', AnalyticAt ℂ (fun ε => Y ε (.cauchy i r') z) 0 :=
    fun r' => by
      have h := hYAn (.cauchy i r'); dsimp only [StoredRayAnalyticOn] at h
      exact b5c_slice_analyticAt_zero h hzThk
  -- Step 1: Overlap persistence ∀ᶠ ε in 𝓝 0, z ∈ O ε i j
  have hev_O : ∀ᶠ ε in 𝓝 (0 : ℂ),
      ε ∈ ball (0 : ℂ) η_5b ∧
      z ∈ launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j ∧
      storedPoint (Y_base ε) i j z ∈ k5Tube δ Rd := by
    have hz'0_eq : launchConjugateTransition (Y 0) (φ₀ 0) i j z = storedPoint (Y_base 0) i j z :=
      (hPtAll 0 h0b).2.2 i j z hz0 |>.1
    have hz'0_in : storedPoint (Y_base 0) i j z ∈ k5Tube δ Rd := by
      rw [← hz'0_eq]
      exact ((hPtAll 0 h0b).1.2.1 j i).2 ((hPtAll 0 h0b).1.2.2.2.2.1 i j hz0)
    -- At ε = 0, flat direction ratio gives ‖ζ₁ 0‖ < 5/4 and ‖ζ₂ 0‖ < 5/4
    have hM0_O0 : M i (0, z) ∈ O₀ 0 i j := by
      rw [← (hThk 0 h0b i z hzThk).1]; exact hz0.2.1
    obtain ⟨_, s₀, τ₀, hhit0, _⟩ := (hHitAt 0 h0b).2 i j (M i (0, z)) hM0_O0
    have hw0_t : M i (0, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk 0 h0b i z hzThk).1]; exact (hThk 0 h0b i z hzThk).2.1
    have hw'0_eq : φ₀ 0 i j (M i (0, z)) = M j (0, storedPoint (Y_base 0) i j z) := by
      have h1 := (hOv 0 h0b i j z hzOvThk).2.2.2.2
      rw [(hThk 0 h0b i z hzThk).1,
        (hThk 0 h0b j _ (self_subset_thickening hm _ hz'0_in)).1] at h1
      exact h1.symm
    have hw'0_t : M j (0, storedPoint (Y_base 0) i j z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk 0 h0b j _ (self_subset_thickening hm _ hz'0_in)).1]
      exact (hThk 0 h0b j _ (self_subset_thickening hm _ hz'0_in)).2.1
    have hcc0 := hcanonR (P.physicalChart i) hw0_t
    have hcc'0 := hcanonR (P.physicalChart j) hw'0_t
    have hk0 : ‖canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z))‖ < 5 :=
      (hHitAt 0 h0b).1.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir (M i (0, z))) hcc0.1 hcc0.2.1 hcc0.2.2
    have hflat_vel : deriv (fun t => γ (0, hitBase (P.physicalChart i) (M i (0, z)),
        canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)), t)) τ₀ =
        nullDir (P.physicalChart i) (M i (0, z) 3, M i (0, z) 4) := by
      have hev : (fun t => γ (0, hitBase (P.physicalChart i) (M i (0, z)),
          canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)), t)) =ᶠ[𝓝 τ₀]
          fun t => hitBase (P.physicalChart i) (M i (0, z)) +
            t • canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hhit0.1)] with t ht
        exact hγ0 _ (mem_ball_zero_iff.mpr hcc0.1) _ (mem_ball_zero_iff.mpr hk0) t ht
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => hitBase (P.physicalChart i) (M i (0, z)) +
          t • canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)))
          (canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z))) τ₀ := by
        simpa using ((hasDerivAt_id τ₀).smul_const
          (canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)))).const_add
          (hitBase (P.physicalChart i) (M i (0, z)))
      rw [hd.deriv]
      show (F (0, hitBase (P.physicalChart i) (M i (0, z)))).mulVec
        (nullDir (P.physicalChart i) (M i (0, z) 3, M i (0, z) 4)) = _
      rw [hF0 _ (mem_ball_zero_iff.mpr hcc0.1), Matrix.one_mulVec]
    have hflat_tgt : canonDir (fun x => F (0, x)) (P.physicalChart j) (φ₀ 0 i j (M i (0, z))) =
        nullDir (P.physicalChart j) (M j (0, storedPoint (Y_base 0) i j z) 3,
          M j (0, storedPoint (Y_base 0) i j z) 4) := by
      rw [hw'0_eq]
      show (F (0, hitBase (P.physicalChart j) (M j (0, storedPoint (Y_base 0) i j z)))).mulVec
        (nullDir (P.physicalChart j) (M j (0, storedPoint (Y_base 0) i j z) 3,
          M j (0, storedPoint (Y_base 0) i j z) 4)) = _
      rw [hF0 _ (mem_ball_zero_iff.mpr hcc'0.1), Matrix.one_mulVec]
    have hdir_eq : nullDir (P.physicalChart i) (M i (0, z) 3, M i (0, z) 4) =
        s₀ • nullDir (P.physicalChart j) (M j (0, storedPoint (Y_base 0) i j z) 3,
          M j (0, storedPoint (Y_base 0) i j z) 4) := by
      rw [← hflat_vel, hhit0.2.2, hflat_tgt]
    obtain ⟨hr1, hr2⟩ := b5c_flat_dir_ratio (P.physicalChart i) (P.physicalChart j)
      (M i (0, z)) (M j (0, storedPoint (Y_base 0) i j z)) s₀ hdir_eq
    have hζ1_0 : ‖if (P.physicalChart i).1 = (P.physicalChart j).1 then M i (0, z) 3 else (M i (0, z) 3)⁻¹‖ < 5 / 4 := by
      split_ifs with h
      · linarith [hw0_t.2.2.2.1]
      · rw [(hr1 h).2]; linarith [hw'0_t.2.2.2.1]
    have hζ2_0 : ‖if (P.physicalChart i).2 = (P.physicalChart j).2 then M i (0, z) 4 else (M i (0, z) 4)⁻¹‖ < 5 / 4 := by
      split_ifs with h
      · linarith [hw0_t.2.2.2.2]
      · rw [(hr2 h).2]; linarith [hw'0_t.2.2.2.2]
    have hM3_c : ContinuousAt (fun ε => M i (ε, z) 3) 0 :=
      (continuous_apply 3).continuousAt.comp hM_an0.continuousAt
    have hM4_c : ContinuousAt (fun ε => M i (ε, z) 4) 0 :=
      (continuous_apply 4).continuousAt.comp hM_an0.continuousAt
    have hζ1_c : ContinuousAt (fun ε =>
        if (P.physicalChart i).1 = (P.physicalChart j).1 then M i (ε, z) 3 else (M i (ε, z) 3)⁻¹) 0 := by
      split_ifs with h
      · exact hM3_c
      · exact hM3_c.inv₀ (hr1 h).1
    have hζ2_c : ContinuousAt (fun ε =>
        if (P.physicalChart i).2 = (P.physicalChart j).2 then M i (ε, z) 4 else (M i (ε, z) 4)⁻¹) 0 := by
      split_ifs with h
      · exact hM4_c
      · exact hM4_c.inv₀ (hr2 h).1
    have he1 : ∀ᶠ ε in 𝓝 (0 : ℂ),
        ‖if (P.physicalChart i).1 = (P.physicalChart j).1 then M i (ε, z) 3 else (M i (ε, z) 3)⁻¹‖ < 5 / 4 :=
      hζ1_c.norm.eventually_lt continuousAt_const hζ1_0
    have he2 : ∀ᶠ ε in 𝓝 (0 : ℂ),
        ‖if (P.physicalChart i).2 = (P.physicalChart j).2 then M i (ε, z) 4 else (M i (ε, z) 4)⁻¹‖ < 5 / 4 :=
      hζ2_c.norm.eventually_lt continuousAt_const hζ2_0
    have he_sp : ∀ᶠ ε in 𝓝 (0 : ℂ), storedPoint (Y_base ε) i j z ∈ k5Tube δ Rd :=
      hsp_an0.continuousAt.preimage_mem_nhds ((b5c_k5Tube_isOpen δ Rd).mem_nhds hz'0_in)
    filter_upwards [isOpen_ball.mem_nhds h0b, he1, he2, he_sp] with ε hε h1 h2 hsp_in
    have hth := hThk ε hε i z hzThk
    have hov := hOv ε hε i j z hzOvThk
    have hphys_c := present.2.2.2.1
    have h3l : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → 1 / 2 < ‖M i (ε, z) 3‖ := fun hne =>
      hov.1 fun heq => hne (by rw [hphys_c i, hphys_c j, heq])
    have h4l : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → 1 / 2 < ‖M i (ε, z) 4‖ := fun hne =>
      hov.2.1 fun heq => hne (by rw [hphys_c i, hphys_c j, heq])
    have hM_O0 : M i (ε, z) ∈ O₀ ε i j :=
      b5c_sky_hit_gives_overlap reparam est sbr (hHitAt ε hε).1 hδ₁R h18R h600T
        (P.physicalChart i) (P.physicalChart j) (hcanonδ _ (by rw [← hth.1]; exact hth.2.1))
        h3l h4l h1 h2
    refine ⟨hε, ⟨hzTube, by show storedMoser (Y_base ε) i false z ∈ O₀ ε i j; rw [hth.1]; exact hM_O0,
      ⟨storedPoint (Y_base ε) i j z, hsp_in, hov.2.2.2.2⟩⟩, hsp_in⟩
  -- Step 2: Radius r_u = 2 * ‖a_i 0‖ * δ₁ and joint analyticity of clock/ray/density/Wronskian near {0} × ball 0 r_u
  have hai_ne0 : an20ChartUnit (Y_base 0) i z ≠ 0 :=
    mul_ne_zero (b5c_sign_ne i) (hThk 0 h0b i z hzThk).2.2.1
  set r_u : ℝ := 2 * ‖an20ChartUnit (Y_base 0) i z‖ * δ₁
  have hr_u : 0 < r_u := by have := norm_pos_iff.mpr hai_ne0; positivity
  -- Open ε-ball around 0 where M i (ε, z) ∈ launchPhysicalTube δ₁ R₁, a_i ε ≠ 0, r_u ≤ ‖a_i ε‖ * ρX / 2, and r_u / ‖a_i ε‖ < r_ode
  have hε_open : ∃ η_s : ℝ, 0 < η_s ∧ η_s ≤ η_5b ∧
      ∀ ε ∈ ball (0 : ℂ) η_s,
        AnalyticAt ℂ (fun e => M i (e, z)) ε ∧
        AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i z) ε ∧
        an20ChartUnit (Y_base ε) i z ≠ 0 ∧
        r_u ≤ ‖an20ChartUnit (Y_base ε) i z‖ * ρX / 2 ∧
        r_u < ‖an20ChartUnit (Y_base ε) i z‖ * r_ode := by
    have hnorm0 : ‖an20ChartUnit (Y_base 0) i z‖ / 2 < ‖an20ChartUnit (Y_base 0) i z‖ := by
      have := norm_pos_iff.mpr hai_ne0; linarith
    have hev_a : ∀ᶠ ε in 𝓝 (0 : ℂ),
        ε ∈ ball (0 : ℂ) η_5b ∧
        AnalyticAt ℂ (fun e => M i (e, z)) ε ∧
        AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i z) ε ∧
        ‖an20ChartUnit (Y_base 0) i z‖ / 2 < ‖an20ChartUnit (Y_base ε) i z‖ :=
      by
        filter_upwards [isOpen_ball.mem_nhds h0b, hM_an0.eventually_analyticAt,
          hai_an0.eventually_analyticAt,
          continuousAt_const.eventually_lt hai_an0.continuousAt.norm hnorm0] with ε h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
    obtain ⟨η_s₀, hη_s₀, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hev_a
    refine ⟨min η_s₀ η_5b, lt_min hη_s₀ hη_5b, min_le_right _ _, fun ε hε => ?_⟩
    obtain ⟨_, hMa, haa, hgt⟩ := hsub ε (ball_subset_ball (min_le_left _ _) hε)
    have hane : an20ChartUnit (Y_base ε) i z ≠ 0 :=
      norm_pos_iff.mp (by have := norm_pos_iff.mpr hai_ne0; linarith)
    refine ⟨hMa, haa, hane, ?_, ?_⟩
    · have : 4 * δ₁ ≤ ρX := by linarith
      nlinarith [norm_pos_iff.mpr hai_ne0]
    · have : 4 * δ₁ < r_ode := by linarith
      nlinarith [norm_pos_iff.mpr hai_ne0]
  obtain ⟨η_s, hη_s, hη_s_le, hε_good⟩ := hε_open
  -- Joint analyticity of (ε, t) ↦ η_i ε t and Φ_i ε t on ball 0 η_s ×ˢ ball 0 ρX
  let η_i : ℂ → ℂ → Point := fun ε t => η_phys i (ε, M i (ε, z)) t
  let Φ_i : ℂ → ℂ → ℂ := fun ε t => Φ_phys i (ε, M i (ε, z)) t
  have hηi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => η_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) := by
    intro w ⟨hw1, hw2⟩
    have hε5 : w.1 ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hw1
    have hMa := (hε_good w.1 hw1).1
    have hMt : M i (w.1, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk w.1 hε5 i z hzThk).1]; exact (hThk w.1 hε5 i z hzThk).2.1
    have hcc := hcanonR (P.physicalChart i) hMt
    have hkK : ‖canonDir (fun x => F (w.1, x)) (P.physicalChart i) (M i (w.1, z))‖ < 5 :=
      (hHitAt w.1 hε5).1.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir (M i (w.1, z))) hcc.1 hcc.2.1 hcc.2.2
    have htT : ‖w.2‖ < T_hit := (mem_ball_zero_iff.mp hw2).trans_le (hρX_jac.trans hρ_jacT)
    have hbaseA : AnalyticAt ℂ (fun e => hitBase (P.physicalChart i) (M i (e, z))) w.1 := by
      refine AnalyticAt.pi fun p => ?_
      unfold hitBase; split_ifs
      · exact analyticAt_const
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt _).comp hMa
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt _).comp hMa
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt _).comp hMa
    have hdirA : AnalyticAt ℂ (fun e => nullDir (P.physicalChart i) (hitDir (M i (e, z)))) w.1 := by
      have h3 : AnalyticAt ℂ (fun e => M i (e, z) 3) w.1 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticAt _).comp hMa
      have h4 : AnalyticAt ℂ (fun e => M i (e, z) 4) w.1 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt _).comp hMa
      refine AnalyticAt.pi fun p => ?_
      show AnalyticAt ℂ (fun e => p1Spinor (P.physicalChart i).1 (M i (e, z) 3) p.1 *
        p1Spinor (P.physicalChart i).2 (M i (e, z) 4) p.2) w.1
      refine AnalyticAt.mul ?_ ?_
      · unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact h3
      · unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact h4
    have hkA : AnalyticAt ℂ (fun e => canonDir (fun x => F (e, x)) (P.physicalChart i) (M i (e, z))) w.1 := by
      refine AnalyticAt.pi fun a' => ?_
      show AnalyticAt ℂ (fun e => ∑ b' : Index,
        F (e, hitBase (P.physicalChart i) (M i (e, z))) a' b' *
          nullDir (P.physicalChart i) (hitDir (M i (e, z))) b') w.1
      exact Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        ((hFA a' b' (w.1, hitBase (P.physicalChart i) (M i (w.1, z)))
            ⟨hε5, mem_ball_zero_iff.mpr hcc.1⟩).comp
          (f := fun e : ℂ => (e, hitBase (P.physicalChart i) (M i (e, z))))
          (analyticAt_id.prod hbaseA)).fun_mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b').analyticAt _).comp hdirA)
    exact (hγA (w.1, hitBase (P.physicalChart i) (M i (w.1, z)),
        canonDir (fun x => F (w.1, x)) (P.physicalChart i) (M i (w.1, z)), w.2)
        ⟨hε5, hcc.1, hkK, htT⟩).comp
      (f := fun v : ℂ × ℂ => (v.1, hitBase (P.physicalChart i) (M i (v.1, z)),
        canonDir (fun x => F (v.1, x)) (P.physicalChart i) (M i (v.1, z)), v.2))
      (analyticAt_fst.prod ((hbaseA.comp (f := Prod.fst) analyticAt_fst).prod
        ((hkA.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)))
  have hΦi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Φ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) := by
    intro w ⟨hw1, hw2⟩
    have hε5 : w.1 ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hw1
    have hMt : M i (w.1, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk w.1 hε5 i z hzThk).1]; exact (hThk w.1 hε5 i z hzThk).2.1
    have hp := (hPhysAll i (w.1, M i (w.1, z)) ⟨hε5, hMt⟩).1 w.2 (ball_subset_ball hρX_jac hw2)
    have hE4_c : AnalyticAt ℂ (fun v : ℂ × ℂ => E4 (v.1, η_i v.1 v.2)) w :=
      (hE4A (w.1, η_i w.1 w.2) ⟨hε5, mem_ball_zero_iff.mpr hp.2.1⟩).comp
        (f := fun v : ℂ × ℂ => (v.1, η_i v.1 v.2)) (analyticAt_fst.prod (hηi_an w ⟨hw1, hw2⟩))
    exact (hdensA (w.1, E4 (w.1, η_i w.1 w.2)) ⟨hε5, mem_ball_zero_iff.mpr hp.2.2.1⟩).comp
      (f := fun v : ℂ × ℂ => (v.1, E4 (v.1, η_i v.1 v.2))) (analyticAt_fst.prod hE4_c)
  -- Clock inverse f_i (ε, u) = an32Time (Φ_i ε) ρX (a_i ε) u jointly analytic on ball 0 η_s ×ˢ ball 0 r_u
  have hrate_d : DifferentiableOn ℂ (fun w : ℂ × ℂ => Φ_i w.1 w.2 ^ 2)
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) :=
    fun w hw => ((hΦi_an w hw).pow 2).differentiableAt.differentiableWithinAt
  have hrate_b : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_i ε t ^ 2 - 1‖ ≤ 1 / 2 := by
    intro ε hε t ht
    have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hε
    have hMt : M i (ε, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk ε hε5 i z hzThk).1]; exact (hThk ε hε5 i z hzThk).2.1
    exact ((hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.2.1
  obtain ⟨_, _, _, _, Tinv, hTinv_an, hTinv_mem, hTinv_uniq, _, _⟩ :=
    hClockFam.2 isOpen_ball hρX0 (fun w : ℂ × ℂ => Φ_i w.1 w.2 ^ 2) hrate_d hrate_b
  have hTinv_eq : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ v ∈ ball (0 : ℂ) (ρX / 2),
      Tinv (ε, v) = an20ClockInv1 (fun t => Φ_i ε t ^ 2) ρX v := by
    intro ε hε v hv
    have hcl := hClock1 hρX0
      (fun t ht => (((hΦi_an (ε, t) ⟨hε, ht⟩).pow 2).comp
        (f := fun s : ℂ => (ε, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt)
      (hrate_b ε hε)
    obtain ⟨ht_mem, ht_eq⟩ := hcl.2.2.2.2.1 v hv
    exact (hTinv_uniq ε hε v hv _ ht_mem ht_eq).symm
  let fi : ℂ → ℂ → ℂ := fun ε u => an32Time (Φ_i ε) ρX (an20ChartUnit (Y_base ε) i z) u
  have hfi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => fi w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := by
    intro w ⟨hw1, hw2⟩
    have hane := (hε_good w.1 hw1).2.2.1
    have hdiv_mem : w.2 / an20ChartUnit (Y_base w.1) i z ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hw2).trans_le (by linarith [(hε_good w.1 hw1).2.2.2.1])
    have hdiv_a : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2 / an20ChartUnit (Y_base v.1) i z) w :=
      analyticAt_snd.div (((hε_good w.1 hw1).2.1).comp (f := Prod.fst) analyticAt_fst) hane
    have hT_a : AnalyticAt ℂ (fun v : ℂ × ℂ => Tinv (v.1, v.2 / an20ChartUnit (Y_base v.1) i z)) w :=
      (hTinv_an (w.1, w.2 / an20ChartUnit (Y_base w.1) i z) ⟨hw1, hdiv_mem⟩).comp
        (f := fun v : ℂ × ℂ => (v.1, v.2 / an20ChartUnit (Y_base v.1) i z)) (analyticAt_fst.prod hdiv_a)
    refine hT_a.congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hw1, hw2⟩] with v ⟨hv1, hv2⟩
    have hv_ne := (hε_good v.1 hv1).2.2.1
    have hv_div : v.2 / an20ChartUnit (Y_base v.1) i z ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hv_ne)]
      exact (mem_ball_zero_iff.mp hv2).trans_le (by linarith [(hε_good v.1 hv1).2.2.2.1])
    exact hTinv_eq v.1 hv1 _ hv_div
  have hfi_mem : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) r_u, fi ε u ∈ ball (0 : ℂ) ρX := by
    intro ε hε u hu
    have hane := (hε_good ε hε).2.2.1
    have hdiv : u / an20ChartUnit (Y_base ε) i z ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hu).trans_le (by linarith [(hε_good ε hε).2.2.2.1])
    show an20ClockInv1 (fun t => Φ_i ε t ^ 2) ρX (u / an20ChartUnit (Y_base ε) i z) ∈ ball (0 : ℂ) ρX
    rw [← hTinv_eq ε hε _ hdiv]
    exact (hTinv_mem ε hε _ hdiv).1
  -- σ_i (ε, u) = Φ_i ε (fi ε u) and Fu ε i j z u jointly analytic on ball 0 η_s ×ˢ ball 0 r_u
  let σ_i : ℂ → ℂ → ℂ := fun ε u => Φ_i ε (fi ε u)
  have hσi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => σ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) :=
    fun w hw => (hΦi_an (w.1, fi w.1 w.2) ⟨hw.1, hfi_mem w.1 hw.1 w.2 hw.2⟩).comp
      (f := fun v : ℂ × ℂ => (v.1, fi v.1 v.2)) (analyticAt_fst.prod (hfi_an w hw))
  have hFu_an : ∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu w.1 i j z w.2 a' b')
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := by
    intro a' b' w ⟨hw1, hw2⟩
    have hε5 : w.1 ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hw1
    have hMa := (hε_good w.1 hw1).1
    have haa := (hε_good w.1 hw1).2.1
    have hane := (hε_good w.1 hw1).2.2.1
    have hMt : M i (w.1, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk w.1 hε5 i z hzThk).1]; exact (hThk w.1 hε5 i z hzThk).2.1
    have hdiv_r : w.2 / an20ChartUnit (Y_base w.1) i z ∈ ball (0 : ℂ) r_ode := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hw2).trans (by rw [mul_comm]; exact (hε_good w.1 hw1).2.2.2.2)
    have hF0_c : ∀ r' c', AnalyticAt ℂ (fun v : ℂ × ℂ =>
        F_0 i ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z) r' c') w := fun r' c' =>
      (hF0A i r' c' ((w.1, M i (w.1, z)), w.2 / an20ChartUnit (Y_base w.1) i z) ⟨⟨hε5, hMt⟩, hdiv_r⟩).comp
        (f := fun v : ℂ × ℂ => ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z))
        ((analyticAt_fst.prod (hMa.comp (f := Prod.fst) analyticAt_fst)).prod
          (analyticAt_snd.div (haa.comp (f := Prod.fst) analyticAt_fst) hane))
    have ha_a : AnalyticAt ℂ (fun v : ℂ × ℂ => an20ChartUnit (Y_base v.1) i z) w :=
      haa.comp (f := Prod.fst) analyticAt_fst
    have ha_inv : AnalyticAt ℂ (fun v : ℂ × ℂ => (an20ChartUnit (Y_base v.1) i z)⁻¹) w :=
      ha_a.inv hane
    have hE : ∀ v : ℂ × ℂ,
        Fu v.1 i j z v.2 0 0 = F_0 i ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z) 0 0 ∧
        Fu v.1 i j z v.2 0 1 = F_0 i ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z) 0 1 *
          an20ChartUnit (Y_base v.1) i z ∧
        Fu v.1 i j z v.2 1 0 = (an20ChartUnit (Y_base v.1) i z)⁻¹ *
          F_0 i ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z) 1 0 ∧
        Fu v.1 i j z v.2 1 1 = (an20ChartUnit (Y_base v.1) i z)⁻¹ *
          F_0 i ((v.1, M i (v.1, z)), v.2 / an20ChartUnit (Y_base v.1) i z) 1 1 *
          an20ChartUnit (Y_base v.1) i z := by
      intro v
      dsimp only [Fu]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by ring, by ring, by ring, by ring⟩
    fin_cases a' <;> fin_cases b'
    · exact (hF0_c 0 0).congr (Filter.Eventually.of_forall fun v => (hE v).1.symm)
    · exact ((hF0_c 0 1).fun_mul ha_a).congr (Filter.Eventually.of_forall fun v => (hE v).2.1.symm)
    · exact (ha_inv.fun_mul (hF0_c 1 0)).congr (Filter.Eventually.of_forall fun v => (hE v).2.2.1.symm)
    · exact ((ha_inv.fun_mul (hF0_c 1 1)).fun_mul ha_a).congr
        (Filter.Eventually.of_forall fun v => (hE v).2.2.2.symm)
  -- Step 3: Jointly analytic Wronskian vector V (ε, u) = b5c_wronskianVec (Fu ε i j z) (σ_i ε) u
  let V : ℂ × ℂ → Fin 2 → ℂ := fun w => b5c_wronskianVec (Fu w.1 i j z) (σ_i w.1) w.2
  have hV_an : ∀ r' : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ × ℂ => V w r')
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := by
    intro r' w hw
    have hσd : AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (σ_i v.1) v.2) w :=
      jetCalc.2.1.2.1 (hσi_an w hw)
    fin_cases r'
    · exact ((hFu_an 1 1 w hw).fun_mul (hσi_an w hw)).fun_sub ((hFu_an 0 1 w hw).fun_mul hσd)
    · exact ((hFu_an 1 0 w hw).neg.fun_mul (hσi_an w hw)).fun_add ((hFu_an 0 0 w hw).fun_mul hσd)
  -- Step 4: For every fixed u ∈ ball 0 r_u, jetTrunc N (fun ε => deriv (fun s => V (ε, s) r') u) = 0
  have hV_deriv_zero : ∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => deriv (fun s => V (ε, s) r') u) = 0 := by
    intro r' u hu
    -- First show jetTrunc N (fun ε => opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u)) = 0
    have hpot_zero : jetTrunc N (fun ε => opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u)) = 0 := by
      let Y_pt : ℂ → Point := fun ε => η_i ε (fi ε u)
      let η_vel : ℂ → Point := fun ε => deriv (η_i ε) (fi ε u)
      have hYpt_an : AnalyticAt ℂ Y_pt 0 :=
        (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩).comp
          (f := fun ε : ℂ => (ε, fi ε u))
          (analyticAt_id.prod ((hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)))
      have hvel_an : ∀ a' : Index, AnalyticAt ℂ (fun ε => η_vel ε a') 0 := by
        intro a'
        have hcomp_an : AnalyticAt ℂ (fun w : ℂ × ℂ => η_i w.1 w.2 a') (0, fi 0 u) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').analyticAt _).comp
            (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩)
        have hd_an : AnalyticAt ℂ (fun w : ℂ × ℂ => deriv (fun t => η_i w.1 t a') w.2) (0, fi 0 u) :=
          jetCalc.2.1.2.1 hcomp_an
        have hfi0_a : AnalyticAt ℂ (fun ε => fi ε u) 0 :=
          (hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)
        refine (hd_an.comp (f := fun ε : ℂ => (ε, fi ε u)) (analyticAt_id.prod hfi0_a)).congr ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
        have hd_pt : DifferentiableAt ℂ (η_i ε) (fi ε u) :=
          ((hηi_an (ε, fi ε u) ⟨hε, hfi_mem ε hε u hu⟩).comp
            (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)).differentiableAt
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').hasFDerivAt.comp_hasDerivAt
          (fi ε u) hd_pt.hasDerivAt).deriv
      have hYpt0_mem : Y_pt 0 ∈ ball (0 : Point) ρ₀ := by
        have hMt0 : M i (0, z) ∈ launchPhysicalTube δ₁ R₁ := by
          rw [← (hThk 0 h0b i z hzThk).1]; exact (hThk 0 h0b i z hzThk).2.1
        exact mem_ball_zero_iff.mpr ((hPhysAll i (0, M i (0, z)) ⟨h0b, hMt0⟩).1 (fi 0 u)
          (ball_subset_ball hρX_jac (hfi_mem 0 (mem_ball_self hη_s) u hu))).1
      have hric_cong : ∀ a' b' : Index,
          jetTrunc N (fun ε => generationRicci (g ε) (Y_pt ε) a' b') =
            jetTrunc N (fun ε => (ε * Λ) * g ε (Y_pt ε) a' b') := fun a' b' =>
        compCong Index N
          (fun w : ℂ × Point => generationRicci (g w.1) w.2 a' b')
          (fun w : ℂ × Point => (w.1 * Λ) * g w.1 w.2 a' b')
          Y_pt Y_pt hYpt_an hYpt_an
          (b5c_joint_ricci_analyticAt g (0, Y_pt 0)
            (fun r' c' => hgA r' c' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩)
            ((hHitAt 0 h0b).1.2.2.2.2.1 (Y_pt 0) (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b')
          ((analyticAt_fst.fun_mul analyticAt_const).fun_mul (hgA a' b' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩))
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hYpt0_mem) fun x hx => hRicCong x hx a' b')
          rfl
      have hpair_eq : (fun ε => opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index,
            generationRicci (g ε) (Y_pt ε) a' b' * (η_vel ε a' * η_vel ε b') := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
        have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hε
        have hMt : M i (ε, z) ∈ launchPhysicalTube δ₁ R₁ := by
          rw [← (hThk ε hε5 i z hzThk).1]; exact (hThk ε hε5 i z hzThk).2.1
        have hp := (hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 (fi ε u)
          (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))
        rw [hp.2.2.2.2.2.2.2.2]
        congr 1
        unfold metricPair Matrix.mulVec dotProduct generationRicci
        simp only [Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      have hric_an : ∀ a' b' : Index, AnalyticAt ℂ (fun ε => generationRicci (g ε) (Y_pt ε) a' b') 0 :=
        fun a' b' => (b5c_joint_ricci_analyticAt g (0, Y_pt 0)
          (fun r' c' => hgA r' c' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩)
          ((hHitAt 0 h0b).1.2.2.2.2.1 (Y_pt 0) (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b').comp
          (f := fun ε : ℂ => (ε, Y_pt ε)) (analyticAt_id.prod hYpt_an)
      have hg_an : ∀ a' b' : Index, AnalyticAt ℂ (fun ε => (ε * Λ) * g ε (Y_pt ε) a' b') 0 :=
        fun a' b' => (analyticAt_id.fun_mul analyticAt_const).fun_mul
          ((hgA a' b' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩).comp
            (f := fun ε : ℂ => (ε, Y_pt ε)) (analyticAt_id.prod hYpt_an))
      have hnull_ev : (fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index,
          ((ε * Λ) * g ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b')) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
        have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hε
        have hMt : M i (ε, z) ∈ launchPhysicalTube δ₁ R₁ := by
          rw [← (hThk ε hε5 i z hzThk).1]; exact (hThk ε hε5 i z hzThk).2.1
        have hnull := ((hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 (fi ε u)
          (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))).2.2.2.2.2.2.2.1
        have hsum_eq : ∑ a' : Index, ∑ b' : Index, ((ε * Λ) * g ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b') =
            (ε * Λ) * metricPair (g ε (Y_pt ε)) (η_vel ε) (η_vel ε) := by
          unfold metricPair Matrix.mulVec dotProduct
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
        rw [hsum_eq, hnull, mul_zero, mul_zero]
      rw [jetCalc.1.2.1 N hpair_eq]
      rw [jetCalc.1.2.2.2.2.2.2.1 N analyticAt_const
        (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b')))]
      rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))]
      have hterm : ∀ a' : Index,
          jetTrunc N (fun ε => ∑ b' : Index, generationRicci (g ε) (Y_pt ε) a' b' * (η_vel ε a' * η_vel ε b')) =
          jetTrunc N (fun ε => ∑ b' : Index, ((ε * Λ) * g ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b')) := by
        intro a'
        rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun b' _ =>
              (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b')),
            jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun b' _ =>
              (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [jetCalc.1.2.2.2.2.2.2.1 N (hric_an a' b') ((hvel_an a').fun_mul (hvel_an b')),
            jetCalc.1.2.2.2.2.2.2.1 N (hg_an a' b') ((hvel_an a').fun_mul (hvel_an b')),
            hric_cong a' b']
      simp_rw [hterm]
      rw [← jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun a' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
          (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))]
      rw [← jetCalc.1.2.2.2.2.2.2.1 N analyticAt_const
        (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b')))]
      rw [jetCalc.1.2.1 N hnull_ev, jetCalc.1.2.2.2.1 N]
    -- Now connect deriv (fun s => V (ε, s) r') u to opticalPotential (M_jac ...) (fi ε u) via Wronskian + resPot
    have hV_eq : (fun ε => deriv (fun s => V (ε, s) r') u) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (if r' = 0 then -(Fu ε i j z u 0 1) else Fu ε i j z u 0 0) *
          (((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) *
            opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hε
      have hane := (hε_good ε hε).2.2.1
      have hMt : M i (ε, z) ∈ launchPhysicalTube δ₁ R₁ := by
        rw [← (hThk ε hε5 i z hzThk).1]; exact (hThk ε hε5 i z hzThk).2.1
      have hF_ode : IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u => M_jac i (ε, M i (ε, z)) (an32Time (Φ_i ε) ρX (an20ChartUnit (Y_base ε) i z) u)))
          (Fu ε i j z) :=
        (hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).2 (an20ChartUnit (Y_base ε) i z) hane
          r_u hr_u (hε_good ε hε).2.2.2.1
      have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs =>
        (hσi_an (ε, s) ⟨hε, hs⟩).comp (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)
      have hW := (b5c_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.2 u hu
      have hσ_ne : σ_i ε u ≠ 0 := by
        intro h0
        have hb := hrate_b ε hε (fi ε u) (hfi_mem ε hε u hu)
        change ‖σ_i ε u ^ 2 - 1‖ ≤ 1 / 2 at hb
        rw [h0] at hb; norm_num at hb
      have hfi_a : AnalyticAt ℂ (fi ε) u :=
        (hfi_an (ε, u) ⟨hε, hu⟩).comp (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)
      have hfi_d : deriv (fi ε) =ᶠ[𝓝 u] fun s => (an20ChartUnit (Y_base ε) i z)⁻¹ * (σ_i ε s)⁻¹ ^ 2 := by
        have htc := hTimeClock (Φ := Φ_i ε) hane (by positivity : 0 < r_u / (2 * ‖an20ChartUnit (Y_base ε) i z‖))
          (by
            have ha0 : 0 < ‖an20ChartUnit (Y_base ε) i z‖ := norm_pos_iff.mpr hane
            have h1 := (hε_good ε hε).2.2.2.1
            have : 4 * (r_u / (2 * ‖an20ChartUnit (Y_base ε) i z‖)) = 2 * r_u / ‖an20ChartUnit (Y_base ε) i z‖ := by ring
            rw [this, div_le_iff₀ ha0]; linarith)
          (fun t ht => ((hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.1)
          (hrate_b ε hε)
        have hu_tc : u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base ε) i z‖ *
            (r_u / (2 * ‖an20ChartUnit (Y_base ε) i z‖))) := by
          have ha0 : ‖an20ChartUnit (Y_base ε) i z‖ ≠ 0 := (norm_pos_iff.mpr hane).ne'
          have : 2 * ‖an20ChartUnit (Y_base ε) i z‖ * (r_u / (2 * ‖an20ChartUnit (Y_base ε) i z‖)) = r_u := by
            field_simp
          rw [this]; exact hu
        filter_upwards [(htc.2.2.2.2.2.2.2.2.1 u hu_tc).2.2.2] with s hs
        rw [hs.deriv, mul_inv, inv_pow]
      have hM_a : AnalyticAt ℂ (M_jac i (ε, M i (ε, z))) (fi ε u) :=
        analyticAt_pi_iff.mpr fun a' => analyticAt_pi_iff.mpr fun b' =>
          (hMjacA i a' b' ((ε, M i (ε, z)), fi ε u) ⟨⟨hε5, hMt⟩,
            ball_subset_ball hρX_jac (hfi_mem ε hε u hu)⟩).comp
            (f := fun t : ℂ => ((ε, M i (ε, z)), t)) (analyticAt_const.prod analyticAt_id)
      have hM_det : (matDeriv 1 (M_jac i (ε, M i (ε, z))) (fi ε u)).det ≠ 0 :=
        ((hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 (fi ε u)
          (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))).2.2.2.2.2.2.1
      have hres := resPot (fun s => M_jac i (ε, M i (ε, z)) (fi ε s)) (M_jac i (ε, M i (ε, z)))
        (fi ε) (σ_i ε) u (an20ChartUnit (Y_base ε) i z)⁻¹ (hσ_u u hu) hσ_ne (inv_ne_zero hane)
        hfi_a hfi_d hM_a hM_det rfl
      fin_cases r'
      · change deriv (fun s => b5c_wronskianVec (Fu ε i j z) (σ_i ε) s 0) u =
          -(Fu ε i j z u 0 1) * (((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) *
            opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u))
        rw [hW.1.deriv, hres]
      · change deriv (fun s => b5c_wronskianVec (Fu ε i j z) (σ_i ε) s 1) u =
          Fu ε i j z u 0 0 * (((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) *
            opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u))
        rw [hW.2.deriv, hres]
    have hcoeff_an : AnalyticAt ℂ (fun ε => (if r' = 0 then -(Fu ε i j z u 0 1) else Fu ε i j z u 0 0) *
        ((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3)) 0 := by
      have hFu0 : AnalyticAt ℂ (fun ε => if r' = 0 then -(Fu ε i j z u 0 1) else Fu ε i j z u 0 0) 0 := by
        fin_cases r'
        · change AnalyticAt ℂ (fun ε => -(Fu ε i j z u 0 1)) 0
          exact ((hFu_an 0 1 (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)).neg
        · change AnalyticAt ℂ (fun ε => Fu ε i j z u 0 0) 0
          exact (hFu_an 0 0 (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)
      have hσ0_a : AnalyticAt ℂ (fun ε => σ_i ε u) 0 :=
        (hσi_an (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
          (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)
      have hσ0_ne : σ_i 0 u ≠ 0 := by
        intro h0
        have hb := hrate_b 0 (mem_ball_self hη_s) (fi 0 u) (hfi_mem 0 (mem_ball_self hη_s) u hu)
        change ‖σ_i 0 u ^ 2 - 1‖ ≤ 1 / 2 at hb
        rw [h0] at hb; norm_num at hb
      exact hFu0.fun_mul (((hai_an0.inv hai_ne0).pow 2).fun_mul ((hσ0_a.inv hσ0_ne).pow 3))
    have hpot_an : AnalyticAt ℂ (fun ε => opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u)) 0 := by
      -- analytic via Ricci potential formula near 0
      have hYpt_an : AnalyticAt ℂ (fun ε => η_i ε (fi ε u)) 0 :=
        (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩).comp
          (f := fun ε : ℂ => (ε, fi ε u))
          (analyticAt_id.prod ((hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)))
      have hYpt0_mem : η_i 0 (fi 0 u) ∈ ball (0 : Point) ρ₀ := by
        have hMt0 : M i (0, z) ∈ launchPhysicalTube δ₁ R₁ := by
          rw [← (hThk 0 h0b i z hzThk).1]; exact (hThk 0 h0b i z hzThk).2.1
        exact mem_ball_zero_iff.mpr ((hPhysAll i (0, M i (0, z)) ⟨h0b, hMt0⟩).1 (fi 0 u)
          (ball_subset_ball hρX_jac (hfi_mem 0 (mem_ball_self hη_s) u hu))).1
      have hvel_an : ∀ a' : Index, AnalyticAt ℂ (fun ε => deriv (η_i ε) (fi ε u) a') 0 := by
        intro a'
        have hcomp_an : AnalyticAt ℂ (fun w : ℂ × ℂ => η_i w.1 w.2 a') (0, fi 0 u) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').analyticAt _).comp
            (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩)
        have hfi0_a : AnalyticAt ℂ (fun ε => fi ε u) 0 :=
          (hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩).comp
            (f := fun ε : ℂ => (ε, u)) (analyticAt_id.prod analyticAt_const)
        refine ((jetCalc.2.1.2.1 hcomp_an).comp
            (f := fun ε : ℂ => (ε, fi ε u)) (analyticAt_id.prod hfi0_a)).congr ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
        have hd_pt : DifferentiableAt ℂ (η_i ε) (fi ε u) :=
          ((hηi_an (ε, fi ε u) ⟨hε, hfi_mem ε hε u hu⟩).comp
            (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)).differentiableAt
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').hasFDerivAt.comp_hasDerivAt
          (fi ε u) hd_pt.hasDerivAt).deriv
      have hsum_an : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index,
          generationRicci (g ε) (η_i ε (fi ε u)) a' b' *
            (deriv (η_i ε) (fi ε u) a' * deriv (η_i ε) (fi ε u) b')) 0 :=
        analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
            ((b5c_joint_ricci_analyticAt g (0, η_i 0 (fi 0 u))
              (fun r' c' => hgA r' c' (0, η_i 0 (fi 0 u)) ⟨h0b, hYpt0_mem⟩)
              ((hHitAt 0 h0b).1.2.2.2.2.1 _ (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b').comp
              (f := fun ε : ℂ => (ε, η_i ε (fi ε u))) (analyticAt_id.prod hYpt_an)).fun_mul
              ((hvel_an a').fun_mul (hvel_an b')))
      refine hsum_an.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hε
      have hMt : M i (ε, z) ∈ launchPhysicalTube δ₁ R₁ := by
        rw [← (hThk ε hε5 i z hzThk).1]; exact (hThk ε hε5 i z hzThk).2.1
      have hp := (hPhysAll i (ε, M i (ε, z)) ⟨hε5, hMt⟩).1 (fi ε u)
        (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))
      rw [hp.2.2.2.2.2.2.2.2]; congr 1
      unfold metricPair Matrix.mulVec dotProduct generationRicci
      simp only [Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    rw [jetCalc.1.2.1 N hV_eq,
      show (fun ε => (if r' = 0 then -(Fu ε i j z u 0 1) else Fu ε i j z u 0 0) *
          (((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) *
            opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u))) =
        fun ε => ((if r' = 0 then -(Fu ε i j z u 0 1) else Fu ε i j z u 0 0) *
          ((an20ChartUnit (Y_base ε) i z)⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3)) *
          opticalPotential (M_jac i (ε, M i (ε, z))) (fi ε u) from funext fun _ => by ring,
      jetCalc.1.2.2.2.2.2.2.1 N hcoeff_an hpot_an, hpot_zero, mul_zero]
  -- Step 5: Ball-constancy + scalar composition at τ ε i j z
  have hτ0_mem : τ 0 i j z ∈ ball (0 : ℂ) r_u := by
    have hM0_O0 : M i (0, z) ∈ O₀ 0 i j := by
      rw [← (hThk 0 h0b i z hzThk).1]; exact hz0.2.1
    obtain ⟨_, s₀, τ₁, hhit0, _⟩ := (hHitAt 0 h0b).2 i j (M i (0, z)) hM0_O0
    have hMt0 : M i (0, z) ∈ launchPhysicalTube δ₁ R₁ := by
      rw [← (hThk 0 h0b i z hzThk).1]; exact (hThk 0 h0b i z hzThk).2.1
    have hw0 := hcanonδ (P.physicalChart i) hMt0
    have hz'0 : storedPoint (Y_base 0) i j z ∈ k5Tube δ Rd := by
      have h1 := (hPtAll 0 h0b).2.2 i j z hz0 |>.1
      change storedPoint (Y 0) i j z ∈ k5Tube δ Rd
      rw [← h1]; exact ((hPtAll 0 h0b).1.2.1 j i).2 ((hPtAll 0 h0b).1.2.2.2.2.1 i j hz0)
    have hw'0 : φ₀ 0 i j (M i (0, z)) ∈ canonChart δ₁ (P.physicalChart j) := by
      have h1 := (hOv 0 h0b i j z hzOvThk).2.2.2.2
      rw [(hThk 0 h0b i z hzThk).1] at h1
      rw [← h1]
      exact hcanonδ _ (hThk 0 h0b j _ (self_subset_thickening hm _ hz'0)).2.1
    obtain ⟨hτ₁_lt, _, _, hν_gt⟩ :=
      (est (g 0) (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) ρ₀ R_hit 5 T_hit
        (hHitAt 0 h0b).1).2.2 δ₁ T_hit hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j)
        (M i (0, z)) (φ₀ 0 i j (M i (0, z))) s₀ τ₁ hw0 hw'0 hhit0
    have hτ₁_ρ : τ₁ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (by linarith)
    have hroot0 : an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t))
        (Y_base 0) i z τ₁ (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
      have hhit0_pt : γ (0, hitBase (P.physicalChart i) (M i (0, z)),
          canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z)), τ₁) =
          hitBase (P.physicalChart j) (φ₀ 0 i j (M i (0, z))) := hhit0.2.1
      show γ (0, hitBase (P.physicalChart i) (storedMoser (Y_base 0) i false z),
        canonDir (fun x => F (0, x)) (P.physicalChart i) (storedMoser (Y_base 0) i false z), τ₁) _ = 0
      rw [(hThk 0 h0b i z hzThk).1, hhit0_pt]; simp [hitBase]
    have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧
        an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t))
          (Y_base 0) i z s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
      ⟨τ₁, hτ₁_ρ, hroot0⟩
    obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
    have hb0 : ‖hitBase (P.physicalChart i) (M i (0, z))‖ < R_hit := hw0.1.trans_le hδ₁R
    have hk0 : ‖canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z))‖ < 5 :=
      (hHitAt 0 h0b).1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hb0 hw0.2.1 hw0.2.2
    have hinj := (hHitAt 0 h0b).1.2.2.2.2.2.2.2.2.2.2.2.2
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
      (hitBase (P.physicalChart i) (M i (0, z)))
      (canonDir (fun x => F (0, x)) (P.physicalChart i) (M i (0, z))) hb0 hk0 (by linarith)
    have heps : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
        an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t))
          (Y_base 0) i z s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = τ₁ := by
      refine hinj _ τ₁ ((mem_ball_zero_iff.mp he1).trans_le (by linarith)) hhit0.1 ?_
      rw [← (hThk 0 h0b i z hzThk).1]; exact he2.trans hroot0.symm
    have hclk_bd := (hClock1 hρX0
      (fun t ht => (((hΦi_an (0, t) ⟨mem_ball_self hη_s, ht⟩).pow 2).comp
        (f := fun s : ℂ => (0, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt)
      (hrate_b 0 (mem_ball_self hη_s))).2.2.1 τ₁ (mem_ball_zero_iff.mpr (by linarith))
    have hrate_eq0 : an20Rate (Y_base 0) (an20PhysRay P.physicalChart (fun x => F (0, x))
        (fun x v t => γ (0, x, v, t)) (Y_base 0) i z) = fun t => Φ_i 0 t ^ 2 := by
      funext t; unfold an20Rate; rw [(hEvEq 0 h0b _).1, (hEvEq 0 h0b _).2]
      show dens (0, E4 (0, γ (0, hitBase _ (storedMoser (Y_base 0) i false z), _, t))) ^ 2 = _
      rw [(hThk 0 h0b i z hzThk).1]
    rw [mem_ball_zero_iff]
    show ‖an20ChartUnit (Y_base 0) i z * an20Clock1 _ _‖ < r_u
    rw [heps, hrate_eq0, norm_mul]
    have ha0 : 0 < ‖an20ChartUnit (Y_base 0) i z‖ := norm_pos_iff.mpr hai_ne0
    change ‖an20Clock1 (fun t => Φ_i 0 t ^ 2) τ₁‖ ≤ 3 / 2 * ‖τ₁‖ at hclk_bd
    have h1 : ‖an20Clock1 (fun t => Φ_i 0 t ^ 2) τ₁‖ < 2 * δ₁ := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 ha0
    linarith
  have hV_const : ∀ r' : Fin 2, jetTrunc N (fun ε => V (ε, τ ε i j z) r') =
      jetTrunc N (fun ε => V (ε, 0) r') := by
    intro r'
    let W : ℂ × ℂ → ℂ := fun w => V w r' - V (w.1, 0) r'
    have hW_an : ∀ t ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ W (0, t) := fun t ht => by
      have hV0 : AnalyticAt ℂ ((fun v : ℂ × ℂ => V v r') ∘ fun v : ℂ × ℂ => (v.1, (0 : ℂ))) (0, t) :=
        (hV_an r' (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩).comp
          (f := fun v : ℂ × ℂ => (v.1, (0 : ℂ))) (analyticAt_fst.prod analyticAt_const)
      exact (hV_an r' (0, t) ⟨mem_ball_self hη_s, ht⟩).fun_sub hV0
    have hW_0 : jetTrunc N (fun ε => W (ε, 0)) = 0 := by
      have : (fun ε => W (ε, 0)) = fun _ => (0 : ℂ) := funext fun ε => sub_self _
      rw [this]; exact jetCalc.1.2.2.2.1 N
    have hW_d : ∀ t ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => deriv (fun s => W (ε, s)) t) = 0 := by
      intro t ht
      have heq : (fun ε => deriv (fun s => W (ε, s)) t) = fun ε => deriv (fun s => V (ε, s) r') t :=
        funext fun ε => deriv_sub_const (V (ε, 0) r')
      rw [heq]; exact hV_deriv_zero r' t ht
    have hW_ball : ∀ t ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => W (ε, t)) = 0 :=
      jetCalc.2.1.2.2.2.2.2.1 N hr_u hW_an hW_0 hW_d
    have hW_τ : jetTrunc N (fun ε => W (ε, τ ε i j z)) = 0 :=
      jetCalc.2.1.2.2.2.2.2.2.2.2.1 N W (fun ε => τ ε i j z)
        (hW_an (τ 0 i j z) hτ0_mem) hτ_an0
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_mem) hW_ball)
    have hVτ_an : AnalyticAt ℂ (fun ε => V (ε, τ ε i j z) r') 0 :=
      (hV_an r' (0, τ 0 i j z) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp
        (f := fun ε : ℂ => (ε, τ ε i j z)) (analyticAt_id.prod hτ_an0)
    have hV0_an : AnalyticAt ℂ (fun ε => V (ε, 0) r') 0 :=
      (hV_an r' (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩).comp
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (analyticAt_id.prod analyticAt_const)
    have hsub := jetCalc.1.2.2.2.2.2.2.2.2.1 N hVτ_an hV0_an
    rw [hW_τ] at hsub
    exact sub_eq_zero.mp hsub.symm
  -- Step 6: Pointwise identity near ε = 0 via T_5_3_density_at_selected_rehit
  have hev_rehit : (fun ε => Y ε (.cauchy j q) (launchConjugateTransition (Y ε) (φ₀ ε) i j z)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ r' : Fin 2, storedOptical (Y ε) i j false z q r' * V (ε, τ ε i j z) r' := by
    have hτ_ball : ∀ᶠ ε in 𝓝 (0 : ℂ), τ ε i j z ∈ ball (0 : ℂ) r_u :=
      hτ_an0.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hτ0_mem)
    filter_upwards [hev_O, isOpen_ball.mem_nhds (mem_ball_self hη_s), hτ_ball] with ε ⟨hε5, hOε, hsp_in⟩ hεs hτ_in
    have hφ_eq : launchConjugateTransition (Y ε) (φ₀ ε) i j z = storedPoint (Y_base ε) i j z :=
      (hPtAll ε hε5).2.2 i j z hOε |>.1
    have hc_eq : an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε) i j z = Y_base ε (.multiplier i j false) z :=
      (hPtAll ε hε5).2.2 i j z hOε |>.2
    set z' := storedPoint (Y_base ε) i j z
    have hz'Thk : z' ∈ thickening m (k5Tube δ Rd) := self_subset_thickening hm _ hsp_in
    have hth_i := hThk ε hε5 i z hzThk
    have hth_j := hThk ε hε5 j z' hz'Thk
    have hov := hOv ε hε5 i j z hzOvThk
    have hM_O0 : M i (ε, z) ∈ O₀ ε i j := by rw [← hth_i.1]; exact hOε.2.1
    obtain ⟨_, s₁, τ₁, hhit1, huniq1⟩ := (hHitAt ε hε5).2 i j (M i (ε, z)) hM_O0
    have hw_i : M i (ε, z) ∈ canonChart δ₁ (P.physicalChart i) := hcanonδ _ (by rw [← hth_i.1]; exact hth_i.2.1)
    have hMj_eq : φ₀ ε i j (M i (ε, z)) = M j (ε, z') := by
      have h1 := hov.2.2.2.2; rw [hth_i.1, hth_j.1] at h1; exact h1.symm
    have hw_j : M j (ε, z') ∈ canonChart δ₁ (P.physicalChart j) := hcanonδ _ (by rw [← hth_j.1]; exact hth_j.2.1)
    have hMj_eq' : hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t))
        T_hit R_hit P.physicalChart i j (M i (ε, z)) = M j (ε, z') := hMj_eq
    rw [hMj_eq'] at hhit1
    have hhit1_pt : γ (ε, hitBase (P.physicalChart i) (M i (ε, z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z)), τ₁) =
        hitBase (P.physicalChart j) (M j (ε, z')) := hhit1.2.1
    have hhit1_vel : deriv (fun u => γ (ε, hitBase (P.physicalChart i) (M i (ε, z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z)), u)) τ₁ =
        s₁ • canonDir (fun x => F (ε, x)) (P.physicalChart j) (M j (ε, z')) := hhit1.2.2
    obtain ⟨hτ₁_lt, hs₁_lo, _, hν_gt⟩ :=
      (est (g ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit
        (hHitAt ε hε5).1).2.2 δ₁ T_hit hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j)
        (M i (ε, z)) (M j (ε, z')) s₁ τ₁ hw_i hw_j hhit1
    have hs₁_ne : s₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hmi_ne : an20ChartUnit (Y_base ε) i z ≠ 0 := mul_ne_zero (b5c_sign_ne i) hth_i.2.2.1
    have hmj_ne : an20ChartUnit (Y_base ε) j z' ≠ 0 := mul_ne_zero (b5c_sign_ne j) hth_j.2.2.1
    -- Ray reparametrization η_j =ᶠ[𝓝 0] fun t => η_i (τ₁ + s₁⁻¹ * t)
    set η_j : ℂ → Point := η_phys j (ε, M j (ε, z'))
    set Φ_j : ℂ → ℂ := Φ_phys j (ε, M j (ε, z'))
    have hη_rel : η_j =ᶠ[𝓝 (0 : ℂ)] fun t => η_i ε (τ₁ + s₁⁻¹ * t) := by
      have hrad_t : 0 < min (T_hit / 2) ((T_hit - ‖τ₁‖) / (‖s₁⁻¹‖ + 1)) :=
        lt_min (half_pos hT_hit) (div_pos (by linarith) (by positivity))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrad_t)] with t ht
      have htn : ‖t‖ < min (T_hit / 2) ((T_hit - ‖τ₁‖) / (‖s₁⁻¹‖ + 1)) := mem_ball_zero_iff.mp ht
      have htT : ‖t‖ < T_hit := lt_of_lt_of_le htn (by linarith [min_le_left (T_hit / 2) ((T_hit - ‖τ₁‖) / (‖s₁⁻¹‖ + 1))])
      have hstT : ‖τ₁ + s₁⁻¹ * t‖ < T_hit := by
        have h1 : ‖t‖ * (‖s₁⁻¹‖ + 1) < T_hit - ‖τ₁‖ :=
          (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le htn (min_le_right _ _))
        calc ‖τ₁ + s₁⁻¹ * t‖ ≤ ‖τ₁‖ + ‖s₁⁻¹ * t‖ := norm_add_le _ _
          _ = ‖τ₁‖ + ‖s₁⁻¹‖ * ‖t‖ := by rw [norm_mul]
          _ < T_hit := by nlinarith [norm_nonneg t]
      have hbi : ‖hitBase (P.physicalChart i) (M i (ε, z))‖ < R_hit := hw_i.1.trans_le hδ₁R
      have hki : ‖canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z))‖ < 5 :=
        (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hbi hw_i.2.1 hw_i.2.2
      have hbj : ‖hitBase (P.physicalChart j) (M j (ε, z'))‖ < R_hit := hw_j.1.trans_le hδ₁R
      have hkj : ‖canonDir (fun x => F (ε, x)) (P.physicalChart j) (M j (ε, z'))‖ < 5 :=
        (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hbj hw_j.2.1 hw_j.2.2
      have hrep := reparam (g ε) (fun x v s => γ (ε, x, v, s)) ρ₀ R_hit 5 T_hit
        (fun y hy => ⟨((hHitAt ε hε5).1.2.2.2.2.1 y hy).1, ((hHitAt ε hε5).1.2.2.2.2.1 y hy).2.2⟩)
        (hHitAt ε hε5).1.2.2.2.2.2.2.1 (hHitAt ε hε5).1.2.2.2.2.2.2.2.2.1
        (hitBase (P.physicalChart i) (M i (ε, z)))
        (canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z)))
        τ₁ s₁⁻¹ hbi hki hhit1.1 (by rw [hhit1_pt]; exact hbj)
        (by rw [hhit1_vel, inv_smul_smul₀ hs₁_ne]; exact hkj) t htT hstT
      rw [hhit1_pt, hhit1_vel, inv_smul_smul₀ hs₁_ne] at hrep
      exact hrep.1
    -- Identify c₀ ε i j (M i (ε, z)) = s₁⁻¹ and cu ε i j z = (mi / mj) * s₁⁻¹
    have hs_speed : hitSpeed (fun x => F (ε, x)) (fun x v s => γ (ε, x, v, s)) T_hit P.physicalChart
        (φ₀ ε) i j (M i (ε, z)) = s₁ := by
      have hex : ∃ s : ℂ, ∃ t : ℂ, canonHitAt (fun x => F (ε, x)) (fun x v u' => γ (ε, x, v, u')) T_hit
          (hitBase (P.physicalChart i) (M i (ε, z)))
          (canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z)))
          (P.physicalChart j) (φ₀ ε i j (M i (ε, z))) s t := ⟨s₁, τ₁, by rw [hMj_eq]; exact hhit1⟩
      obtain ⟨t', ht'⟩ := Classical.epsilon_spec hex
      have ht'' : canonHitAt (fun x => F (ε, x)) (fun x v u' => γ (ε, x, v, u')) T_hit
          (hitBase (P.physicalChart i) (M i (ε, z)))
          (canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z)))
          (P.physicalChart j) (M j (ε, z'))
          (hitSpeed (fun x => F (ε, x)) (fun x v s => γ (ε, x, v, s)) T_hit P.physicalChart
            (φ₀ ε) i j (M i (ε, z))) t' := by
        rw [← hMj_eq]; exact ht'
      exact (unique (g ε) (fun x => F (ε, x)) (fun x v u' => γ (ε, x, v, u')) ρ₀ R_hit 5 T_hit δ₁ T_hit
        (hHitAt ε hε5).1 hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j)
        (M i (ε, z)) (M j (ε, z')) (M j (ε, z')) _ s₁ t' τ₁ hw_i hw_j hw_j ht'' hhit1).2.1
    have hcu_val : ((cu ε i j z : ℂˣ) : ℂ) =
        (an20ChartUnit (Y_base ε) i z / an20ChartUnit (Y_base ε) j z') * s₁⁻¹ := by
      have h1 : ((cu ε i j z : ℂˣ) : ℂ) = Y_base ε (.multiplier i j false) z := by
        simp only [cu, hov.2.2.1, ↓reduceDIte, Units.val_mk0]
      rw [h1, ← hc_eq]
      unfold an49NormalizedMultiplier an20ChartUnit an20Unit
      show (generationHilbertFrameSign j / generationHilbertFrameSign i) *
        c₀ ε i j (storedMoser (Y_base ε) i false z) * Y_base ε (.moserMultiplier i false) z *
          Y_base ε (.moserMultiplier j true) (launchConjugateTransition (Y ε) (φ₀ ε) i j z) = _
      rw [hth_i.1, hφ_eq]
      have hc0_eq : c₀ ε i j (M i (ε, z)) = s₁⁻¹ := by unfold c₀ hitContactScale; rw [hs_speed]
      have hμj_inv : Y_base ε (.moserMultiplier j true) z' = (Y_base ε (.moserMultiplier j false) z')⁻¹ :=
        inv_eq_of_mul_eq_one_right hth_j.2.2.2 |>.symm
      rw [hc0_eq, hμj_inv]
      have hsign : generationHilbertFrameSign j / generationHilbertFrameSign i =
          generationHilbertFrameSign i / generationHilbertFrameSign j := by
        rw [div_eq_div_iff (b5c_sign_ne i) (b5c_sign_ne j), ← sq, ← sq, b5c_sign_sq i, b5c_sign_sq j]
      rw [hsign]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    -- Identify ci τ₁ = τ ε i j z
    set ci : ℂ → ℂ := fun t => an20ChartUnit (Y_base ε) i z * an20Clock1 (fun s => Φ_i ε s ^ 2) t
    set fj : ℂ → ℂ := an32Time Φ_j ρX (an20ChartUnit (Y_base ε) j z')
    have hci_τ₁ : ci τ₁ = τ ε i j z := by
      have hτ₁_ρ : τ₁ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (by linarith)
      have hroot : an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v s => γ (ε, x, v, s))
          (Y_base ε) i z τ₁ (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
        show γ (ε, hitBase _ (storedMoser (Y_base ε) i false z), _, τ₁) _ = 0
        rw [hth_i.1, hhit1_pt]; simp [hitBase]
      have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t))
            (Y_base ε) i z s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
        ⟨τ₁, hτ₁_ρ, hroot⟩
      obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
      have hbi : ‖hitBase (P.physicalChart i) (M i (ε, z))‖ < R_hit := hw_i.1.trans_le hδ₁R
      have hki : ‖canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z))‖ < 5 :=
        (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hbi hw_i.2.1 hw_i.2.2
      have hinj := (hHitAt ε hε5).1.2.2.2.2.2.2.2.2.2.2.2.2
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
        (hitBase (P.physicalChart i) (M i (ε, z)))
        (canonDir (fun x => F (ε, x)) (P.physicalChart i) (M i (ε, z))) hbi hki (by linarith)
      have heps : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t))
            (Y_base ε) i z s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = τ₁ := by
        refine hinj _ τ₁ ((mem_ball_zero_iff.mp he1).trans_le (by linarith)) hhit1.1 ?_
        rw [← hth_i.1]; exact he2.trans hroot.symm
      have hreq : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
          (fun x v t => γ (ε, x, v, t)) (Y_base ε) i z) = fun s => Φ_i ε s ^ 2 := by
        funext s; unfold an20Rate; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]
        show dens (ε, E4 (ε, γ (ε, hitBase _ (storedMoser (Y_base ε) i false z), _, s))) ^ 2 = _
        rw [hth_i.1]
      show an20ChartUnit (Y_base ε) i z * an20Clock1 (fun s => Φ_i ε s ^ 2) τ₁ =
        an20ChartUnit (Y_base ε) i z * an20Clock1 _ _
      rw [heps, hreq]
    -- Apply T_5_3_density_at_selected_rehit
    have hClock_i := hClock1 hρX0
      (fun t ht => (((hΦi_an (ε, t) ⟨hεs, ht⟩).pow 2).comp
        (f := fun s : ℂ => (ε, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt)
      (hrate_b ε hεs)
    have hΦj_an : ∀ t ∈ ball (0 : ℂ) ρX, AnalyticAt ℂ Φ_j t := fun t ht =>
      ((hPhysAll j (ε, M j (ε, z')) ⟨hε5, by rw [← hth_j.1]; exact hth_j.2.1⟩).1 t
        (ball_subset_ball hρX_jac ht)).2.2.2.1
    have hΦj_b : ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_j t ^ 2 - 1‖ ≤ 1 / 2 := fun t ht =>
      ((hPhysAll j (ε, M j (ε, z')) ⟨hε5, by rw [← hth_j.1]; exact hth_j.2.1⟩).1 t
        (ball_subset_ball hρX_jac ht)).2.2.2.2.1
    have htc_j := hTimeClock (Φ := Φ_j) hmj_ne hδ₁ (by linarith) hΦj_an hΦj_b
    have hΦ_τ₁_ne : dens (ε, E4 (ε, η_i ε τ₁)) ≠ 0 := by
      intro h0
      have hb := hrate_b ε hεs τ₁ (mem_ball_zero_iff.mpr (by linarith))
      change ‖dens (ε, E4 (ε, η_i ε τ₁)) ^ 2 - 1‖ ≤ 1 / 2 at hb
      rw [h0] at hb; norm_num at hb
    have hηj0 : η_j 0 = η_i ε τ₁ := by
      have hbj : ‖hitBase (P.physicalChart j) (M j (ε, z'))‖ < R_hit := hw_j.1.trans_le hδ₁R
      have hkj : ‖canonDir (fun x => F (ε, x)) (P.physicalChart j) (M j (ε, z'))‖ < 5 :=
        (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hbj hw_j.2.1 hw_j.2.2
      exact ((hHitAt ε hε5).1.2.2.2.2.2.2.1.2 _ _ hbj hkj).1.trans hhit1.2.1.symm
    have hfj_d0 : HasDerivAt fj (an20ChartUnit (Y_base ε) j z' * dens (ε, E4 (ε, η_i ε τ₁)) ^ 2)⁻¹ 0 := by
      have hd0 := (htc_j.2.2.2.2.2.2.2.2.1 0 htc_j.2.2.1).2.2.2.self_of_nhds
      dsimp only at hd0
      rw [htc_j.2.2.2.1] at hd0
      change HasDerivAt fj (an20ChartUnit (Y_base ε) j z' * dens (ε, E4 (ε, η_j 0)) ^ 2)⁻¹ 0 at hd0
      rwa [hηj0] at hd0
    have hfici : fi ε ∘ ci =ᶠ[𝓝 τ₁] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith : ‖τ₁‖ < ρX / 3))] with t ht
      show an20ClockInv1 (fun s => Φ_i ε s ^ 2) ρX
        (an20ChartUnit (Y_base ε) i z * an20Clock1 (fun s => Φ_i ε s ^ 2) t /
          an20ChartUnit (Y_base ε) i z) = t
      rw [mul_div_cancel_left₀ _ hmi_ne]
      exact (hClock_i.2.2.2.2.2 t ht).2
    have hci_d : HasDerivAt ci (an20ChartUnit (Y_base ε) i z * dens (ε, E4 (ε, η_i ε τ₁)) ^ 2) τ₁ :=
      (hClock_i.2.1 τ₁ (mem_ball_zero_iff.mpr (by linarith))).const_mul _
    have hσ_diff : DifferentiableAt ℂ
        ((fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_i ε ∘ fi ε) (ci τ₁) := by
      rw [hci_τ₁]
      exact ((hσi_an (ε, τ ε i j z) ⟨hεs, hτ_in⟩).comp
        (f := fun s : ℂ => (ε, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hreh := (rehit (fun y => E4 (ε, y)) (fun y => dens (ε, y)) (η_i ε) η_j ci (fi ε) fj
      τ₁ s₁⁻¹ (an20ChartUnit (Y_base ε) i z) (an20ChartUnit (Y_base ε) j z')
      hη_rel htc_j.2.2.2.1 hmj_ne hΦ_τ₁_ne hfici hci_d hfj_d0 hσ_diff).2.2.2
    rw [hci_τ₁, ← hcu_val] at hreh
    -- Connect opticalCauchyJet (σ_j) 0 to Y ε (.cauchy j q) (φ ε i j z) and opticalCauchyJet (σ_i) (τ ε i j z) to Fu *ᵥ V
    have hσj_eq : (Y_base ε (.density false) ∘ X ε j z') =
        (fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_j ∘ fj := by
      funext s
      show Y_base ε (.density false) (storedEval (Y_base ε) false (an20PhysRay P.physicalChart
        (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) j z'
        (an20ClockInv1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart
          (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) j z')) ρX
          (s / an20ChartUnit (Y_base ε) j z')))) = _
      have hreq_j : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
          (fun x v t => γ (ε, x, v, t)) (Y_base ε) j z') = fun t => Φ_j t ^ 2 := by
        funext t; unfold an20Rate; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]
        show dens (ε, E4 (ε, γ (ε, hitBase _ (storedMoser (Y_base ε) j false z'), _, t))) ^ 2 = _
        rw [hth_j.1]
      rw [hreq_j, (hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]
      show dens (ε, E4 (ε, γ (ε, hitBase _ (storedMoser (Y_base ε) j false z'), _, _))) = _
      rw [hth_j.1]; rfl
    have hσi_eq : (fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_i ε ∘ fi ε = σ_i ε := rfl
    have hF_ode := (hPhysAll i (ε, M i (ε, z)) ⟨hε5, by rw [← hth_i.1]; exact hth_i.2.1⟩).2
      (an20ChartUnit (Y_base ε) i z) hmi_ne r_u hr_u (hε_good ε hεs).2.2.2.1
    have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs =>
      (hσi_an (ε, s) ⟨hεs, hs⟩).comp (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)
    have hWmul := (b5c_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.1 (τ ε i j z) hτ_in
    have hLHS_eq : Y ε (.cauchy j q) (launchConjugateTransition (Y ε) (φ₀ ε) i j z) =
        opticalCauchyJet ((fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_j ∘ fj) 0 q := by
      rw [hφ_eq]; show opticalCauchyJet (Y_base ε (.density false) ∘ X ε j z') 0 q = _
      rw [hσj_eq]
    rw [hLHS_eq, hreh, hσi_eq, ← hWmul, Matrix.mulVec_mulVec]
    rfl
  -- Step 7: Combine jetTrunc along V(ε, 0) = opticalCauchyJet (σ_i ε) 0 = Y ε (.cauchy i ·) z
  have hev_V0 : ∀ r' : Fin 2, (fun ε => V (ε, 0) r') =ᶠ[𝓝 (0 : ℂ)] fun ε => Y ε (.cauchy i r') z := by
    intro r'
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hεs
    have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_s_le hεs
    have hth_i := hThk ε hε5 i z hzThk
    have hmi_ne := (hε_good ε hεs).2.2.1
    have hF_ode := (hPhysAll i (ε, M i (ε, z)) ⟨hε5, by rw [← hth_i.1]; exact hth_i.2.1⟩).2
      (an20ChartUnit (Y_base ε) i z) hmi_ne r_u hr_u (hε_good ε hεs).2.2.2.1
    have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs =>
      (hσi_an (ε, s) ⟨hεs, hs⟩).comp (f := fun t : ℂ => (ε, t)) (analyticAt_const.prod analyticAt_id)
    have hW0 := congrFun (b5c_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).1 r'
    have hσi_X : Y_base ε (.density false) ∘ X ε i z = σ_i ε := by
      funext s
      have hreq_i : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
          (fun x v t => γ (ε, x, v, t)) (Y_base ε) i z) = fun t => Φ_i ε t ^ 2 := by
        funext t; unfold an20Rate; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]
        show dens (ε, E4 (ε, γ (ε, hitBase _ (storedMoser (Y_base ε) i false z), _, t))) ^ 2 = _
        rw [hth_i.1]
      show Y_base ε (.density false) (storedEval (Y_base ε) false (an20PhysRay P.physicalChart
        (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i z
        (an20ClockInv1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart
          (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i z)) ρX
          (s / an20ChartUnit (Y_base ε) i z)))) = _
      rw [hreq_i, (hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]
      show dens (ε, E4 (ε, γ (ε, hitBase _ (storedMoser (Y_base ε) i false z), _, _))) = _
      rw [hth_i.1]; rfl
    show V (ε, 0) r' = opticalCauchyJet (Y_base ε (.density false) ∘ X ε i z) 0 r'
    rw [hσi_X]; exact hW0
  have hVτ_an : ∀ r' : Fin 2, AnalyticAt ℂ (fun ε => V (ε, τ ε i j z) r') 0 := fun r' =>
    (hV_an r' (0, τ 0 i j z) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp
      (f := fun ε : ℂ => (ε, τ ε i j z)) (analyticAt_id.prod hτ_an0)
  dsimp only [normalized]
  rw [jetCalc.1.2.1 N hev_rehit,
    jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun r' _ => (hOpt_an0 q r').fun_mul (hVτ_an r')]
  have hRHS_eq : jetTrunc N (fun ε => ((storedOptical (Y ε) i j false z).mulVec
      (fun r' => Y ε (.cauchy i r') z)) q) =
      ∑ r' : Fin 2, jetTrunc N (fun ε => storedOptical (Y ε) i j false z q r') *
        jetTrunc N (fun ε => Y ε (.cauchy i r') z) := by
    show jetTrunc N (fun ε => ∑ r' : Fin 2, storedOptical (Y ε) i j false z q r' * Y ε (.cauchy i r') z) = _
    rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun r' _ => (hOpt_an0 q r').fun_mul (hCau_an0 r')]
    exact Finset.sum_congr rfl fun r' _ => jetCalc.1.2.2.2.2.2.2.1 N (hOpt_an0 q r') (hCau_an0 r')
  rw [hRHS_eq]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [jetCalc.1.2.2.2.2.2.2.1 N (hOpt_an0 q r') (hVτ_an r'), hV_const r', jetCalc.1.2.1 N (hev_V0 r')]

end ProjectiveTwistorEinsteinGerms.Cards

end
