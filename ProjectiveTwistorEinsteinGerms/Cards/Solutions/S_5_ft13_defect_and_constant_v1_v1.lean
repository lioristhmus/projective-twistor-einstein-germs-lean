module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology BigOperators

private class FT13DefectConstCtx : Prop where
  u1 : T_5_jet_coeff_basic
  u2 : T_6_jet_coeff_trunc_formula
  u3 : T_6_jet_trunc_lift
  u4 : T_6_jet_trunc_residue
  u5 : T_6_jet_trunc_ring_hom

private abbrev C_5_jet_coeff_basic [h : FT13DefectConstCtx] : T_5_jet_coeff_basic := h.u1
private abbrev C_6_jet_coeff_trunc_formula [h : FT13DefectConstCtx] : T_6_jet_coeff_trunc_formula := h.u2
private abbrev C_6_jet_trunc_lift [h : FT13DefectConstCtx] : T_6_jet_trunc_lift := h.u3
private abbrev C_6_jet_trunc_residue [h : FT13DefectConstCtx] : T_6_jet_trunc_residue := h.u4
private abbrev C_6_jet_trunc_ring_hom [h : FT13DefectConstCtx] : T_6_jet_trunc_ring_hom := h.u5


private theorem ft12_state_add (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ)
    (l : K5Chart) (w : P9Pt)
    (h₁ : DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε l w t)) 0)
    (h₂ : DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε l w t)) 0) :
    finiteSourceState { L with density := fun e x => d₁ e x + d₂ e x } ε l w =
      finiteSourceState { L with density := d₁ } ε l w +
        finiteSourceState { L with density := d₂ } ε l w := by
  funext q
  fin_cases q
  · rfl
  · show deriv (fun t => d₁ ε (L.rayPoint ε l w t) + d₂ ε (L.rayPoint ε l w t)) 0 =
      deriv (fun t => d₁ ε (L.rayPoint ε l w t)) 0 + deriv (fun t => d₂ ε (L.rayPoint ε l w t)) 0
    exact deriv_add h₁ h₂

private theorem ft12_state_smul (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ)
    (ε : ℂ) (l : K5Chart) (w : P9Pt)
    (h : DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε l w t)) 0) :
    finiteSourceState { L with density := fun e x => g e * d e x } ε l w =
      g ε • finiteSourceState { L with density := d } ε l w := by
  funext q
  fin_cases q
  · rfl
  · show deriv (fun t => g ε * d ε (L.rayPoint ε l w t)) 0 =
      g ε * deriv (fun t => d ε (L.rayPoint ε l w t)) 0
    exact deriv_const_mul (g ε) h

/-- The defect is additive in the density. -/
private theorem ft12_defect_density_add (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ)
    (i j : K5Chart) (z : P9Pt)
    (h₁ : ∀ l w, DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε l w t)) 0)
    (h₂ : ∀ l w, DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε l w t)) 0) :
    finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z =
      finiteSourceOpticalDefect { L with density := d₁ } ε i j z +
        finiteSourceOpticalDefect { L with density := d₂ } ε i j z := by
  have hs := fun l w => ft12_state_add L d₁ d₂ ε l w (h₁ l w) (h₂ l w)
  unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
  rcases _hr : L.raw ε with ⟨x1, x2, φ, x4, c, x6, x7, x8, x9, x10, x11⟩
  simp only [hs, Matrix.mulVec_add]
  abel

/-- The defect is homogeneous under multiplication of the density by a function of the
amplitude. -/
private theorem ft12_defect_density_smul (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt)
    (h : ∀ l w, DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε l w t)) 0) :
    finiteSourceOpticalDefect { L with density := fun e x => g e * d e x } ε i j z =
      g ε • finiteSourceOpticalDefect { L with density := d } ε i j z := by
  have hs := fun l w => ft12_state_smul L g d ε l w (h l w)
  unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
  rcases _hr : L.raw ε with ⟨x1, x2, φ, x4, c, x6, x7, x8, x9, x10, x11⟩
  simp only [hs, Matrix.mulVec_smul, smul_sub]

private theorem ft12_trace_metric :
    ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * FixedTangent.metric a b = 4 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
    FixedTangent.metric, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]

/-- The trace-free part of a multiple of the flat metric vanishes. -/
private theorem ft12_tf_etaMul (f : D5Poly) : d5TF (d5EtaMul f) = 0 := by
  have e : ∀ a b, d5Ev2 a b (d5EtaMul f) = FixedTangent.metric a b • f := fun _ _ => rfl
  have htr : d5Trace (d5EtaMul f) = (4 : ℂ) • f := by
    simp only [d5Trace, LinearMap.sum_apply, LinearMap.smul_apply, e, smul_smul,
      ← Finset.sum_smul, ft12_trace_metric]
  show d5EtaMul f - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5EtaMul f)) = 0
  rw [htr, map_smul, smul_smul]
  norm_num



/-! ### Part 1: Highest-order jet multiplication and truncation -/

private theorem ft13_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

/-- Multiplication by `highestGenerator N = ε^(N+1)` in `A_{N+1}` reads only the residue. -/
private theorem ft13_highestGenerator_mul [FT13DefectConstCtx] (N : ℕ) (a : JetAlgebra (N + 1)) :
    highestGenerator N * a = residue (N + 1) a • highestGenerator N := by
  have hpow_mk : ∀ l : ℕ, parameter (N + 1) ^ l =
      AdjoinRoot.mk (vanishingPolynomial (N + 1)) (Polynomial.X ^ l) := fun l => by
    show AdjoinRoot.root (vanishingPolynomial (N + 1)) ^ l = _
    rw [map_pow, AdjoinRoot.mk_X]
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    change parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ, hpow_mk,
      show Polynomial.X ^ (N + 1 + 1) = vanishingPolynomial (N + 1) from rfl,
      AdjoinRoot.mk_self]
  have ha : a = AdjoinRoot.mk (vanishingPolynomial (N + 1))
      (∑ n ∈ Finset.range (N + 2),
        Polynomial.C (ampTaylorCoeff (jetLift (N + 1) a) n) * Polynomial.X ^ n) :=
    (C_6_jet_trunc_lift (N + 1) a).symm
  rw [ha, map_sum, Finset.mul_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  change highestGenerator N *
      (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) n) *
        parameter (N + 1) ^ n) =
    residue (N + 1)
      (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) n) *
        parameter (N + 1) ^ n) • highestGenerator N
  cases n with
  | zero =>
    rw [pow_zero, mul_one, (residue (N + 1)).commutes]
    change highestGenerator N *
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) 0) =
      ampTaylorCoeff (jetLift (N + 1) a) 0 • highestGenerator N
    rw [Algebra.smul_def, mul_comm]
  | succ m =>
    have hlhs : highestGenerator N *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) (m + 1)) *
          parameter (N + 1) ^ (m + 1)) = 0 := by
      calc highestGenerator N *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) (m + 1)) *
              parameter (N + 1) ^ (m + 1))
          = algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) (m + 1)) *
              parameter (N + 1) ^ m * (highestGenerator N * parameter (N + 1)) := by ring
        _ = 0 := by rw [hkill, mul_zero]
    have hrhs : residue (N + 1)
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff (jetLift (N + 1) a) (m + 1)) *
          parameter (N + 1) ^ (m + 1)) = 0 := by
      rw [map_mul, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero m), mul_zero]
    rw [hlhs, hrhs, zero_smul]

/-- `jetTrunc M (fun ε => ε) = parameter M`. -/
private theorem ft13_jetTrunc_id [FT13DefectConstCtx] (M : ℕ) : jetTrunc M (fun ε : ℂ => ε) = parameter M := by
  cases M with
  | zero =>
    have hp0 : parameter 0 = 0 := by
      show AdjoinRoot.root (vanishingPolynomial 0) = 0
      rw [← AdjoinRoot.mk_X]
      have hv : vanishingPolynomial 0 = Polynomial.X := by rw [vanishingPolynomial, pow_one]
      rw [hv]
      exact AdjoinRoot.mk_self
    rw [hp0]
    apply (C_5_jet_coeff_basic 0).2.2.2.2.2
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [C_6_jet_coeff_trunc_formula]
    simp only [le_refl, ↓reduceIte]
    have hz : jetCoeff 0 0 0 = 0 := by
      have h := (C_5_jet_coeff_basic 0).2.2.2.1 0 0
      simpa using h
    rw [hz]
    simp [ampTaylorCoeff]
  | succ m =>
    have hder1 : iteratedDeriv 1 (fun ε : ℂ => ε) = fun _ => (1 : ℂ) := by
      funext x
      rw [iteratedDeriv_one]
      exact (hasDerivAt_id' x).deriv
    have hder2 : ∀ j : ℕ, iteratedDeriv (j + 2) (fun ε : ℂ => ε) = fun _ => (0 : ℂ) := by
      intro j
      induction j with
      | zero =>
        funext x
        change iteratedDeriv (1 + 1) (fun ε : ℂ => ε) x = 0
        rw [iteratedDeriv_succ, hder1]
        exact deriv_const x (1 : ℂ)
      | succ j ih =>
        funext x
        change iteratedDeriv ((j + 2) + 1) (fun ε : ℂ => ε) x = 0
        rw [iteratedDeriv_succ, ih]
        exact deriv_const x (0 : ℂ)
    apply (C_5_jet_coeff_basic (m + 1)).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    have hrhs : jetCoeff (m + 1) (parameter (m + 1)) k = if k = 1 then 1 else 0 := by
      simpa [pow_one] using (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 1 k (by omega)
    rw [hrhs]
    match k with
    | 0 => simp [ampTaylorCoeff]
    | 1 =>
      simp only [↓reduceIte, ampTaylorCoeff, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_one]
      exact (hasDerivAt_id' (0 : ℂ)).deriv
    | j + 2 =>
      have hne : j + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      unfold ampTaylorCoeff
      rw [hder2 j, smul_zero]

/-- `jetTrunc M (fun ε => ε ^ n) = parameter M ^ n`. -/
private theorem ft13_jetTrunc_pow [FT13DefectConstCtx] (M n : ℕ) : jetTrunc M (fun ε : ℂ => ε ^ n) = parameter M ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ((C_6_jet_trunc_ring_hom M (fun _ => 1) (fun _ => 1)
      analyticAt_const analyticAt_const).2.2 1).trans (map_one _)
  | succ n ih =>
    have h1 : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) 0 := (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow n
    have h2 : AnalyticAt ℂ (fun ε : ℂ => ε) 0 := analyticAt_id
    have hmul := (C_6_jet_trunc_ring_hom M (fun ε => ε ^ n) (fun ε => ε) h1 h2).2.1
    simp only [pow_succ]
    rw [hmul, ih, ft13_jetTrunc_id]

/-- `jetTrunc (N + 1) (fun ε => ε ^ (N + 1)) = highestGenerator N`. -/
private theorem ft13_jetTrunc_pow_highest [FT13DefectConstCtx] (N : ℕ) :
    jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N :=
  ft13_jetTrunc_pow (N + 1) (N + 1)

/-- Truncating `ε^(N+1) * f ε` at order `N + 1` reads only `f 0`. -/
private theorem ft13_jetTrunc_mul_highest [FT13DefectConstCtx] (N : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * f ε) = f 0 • highestGenerator N := by
  have hp : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 :=
    (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (N + 1)
  rw [(C_6_jet_trunc_ring_hom (N + 1) _ f hp hf).2.1, ft13_jetTrunc_pow_highest,
    ft13_highestGenerator_mul, C_6_jet_trunc_residue]

/-! ### Part 2: Localized density linearity and highest-order optical defect shift -/

private theorem ft13_state_add (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ)
    (l : K5Chart) (w : P9Pt)
    (h₁ : DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε l w t)) 0)
    (h₂ : DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε l w t)) 0) :
    finiteSourceState { L with density := fun e x => d₁ e x + d₂ e x } ε l w =
      finiteSourceState { L with density := d₁ } ε l w +
        finiteSourceState { L with density := d₂ } ε l w := by
  funext q
  fin_cases q
  · rfl
  · show deriv (fun t => d₁ ε (L.rayPoint ε l w t) + d₂ ε (L.rayPoint ε l w t)) 0 =
      deriv (fun t => d₁ ε (L.rayPoint ε l w t)) 0 + deriv (fun t => d₂ ε (L.rayPoint ε l w t)) 0
    exact deriv_add h₁ h₂

private theorem ft13_state_smul (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ)
    (ε : ℂ) (l : K5Chart) (w : P9Pt)
    (h : DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε l w t)) 0) :
    finiteSourceState { L with density := fun e x => g e * d e x } ε l w =
      g ε • finiteSourceState { L with density := d } ε l w := by
  funext q
  fin_cases q
  · rfl
  · show deriv (fun t => g ε * d ε (L.rayPoint ε l w t)) 0 =
      g ε * deriv (fun t => d ε (L.rayPoint ε l w t)) 0
    exact deriv_const_mul (g ε) h

/-- Pointwise density additivity of `finiteSourceOpticalDefect`, requiring ray differentiability
only at `(i, z)` and `(j, φ i j z)`. -/
private theorem ft13_defect_density_add_at (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ)
    (i j : K5Chart) (z : P9Pt)
    (h₁i : DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε i z t)) 0)
    (h₂i : DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε i z t)) 0)
    (h₁j : match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε j (φ i j z) t)) 0)
    (h₂j : match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε j (φ i j z) t)) 0) :
    finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z =
      finiteSourceOpticalDefect { L with density := d₁ } ε i j z +
        finiteSourceOpticalDefect { L with density := d₂ } ε i j z := by
  unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
  rcases hr : L.raw ε with ⟨x1, x2, φ, x4, c, x6, x7, x8, x9, x10, x11⟩
  rw [hr] at h₁j h₂j
  have hsi := ft13_state_add L d₁ d₂ ε i z h₁i h₂i
  have hsj := ft13_state_add L d₁ d₂ ε j (φ i j z) h₁j h₂j
  simp only [hsi, hsj, Matrix.mulVec_add]
  abel

/-- Pointwise density scaling of `finiteSourceOpticalDefect`, requiring ray differentiability
only at `(i, z)` and `(j, φ i j z)`. -/
private theorem ft13_defect_density_smul_at (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt)
    (hi : DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε i z t)) 0)
    (hj : match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε j (φ i j z) t)) 0) :
    finiteSourceOpticalDefect { L with density := fun e x => g e * d e x } ε i j z =
      g ε • finiteSourceOpticalDefect { L with density := d } ε i j z := by
  unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
  rcases hr : L.raw ε with ⟨x1, x2, φ, x4, c, x6, x7, x8, x9, x10, x11⟩
  rw [hr] at hj
  have hsi := ft13_state_smul L g d ε i z hi
  have hsj := ft13_state_smul L g d ε j (φ i j z) hj
  simp only [hsi, hsj, Matrix.mulVec_smul, smul_sub]

/-- Jet-level additivity of `finiteSourceOpticalDefect` in the density. -/
private theorem ft13_defect_jetTrunc_add [FT13DefectConstCtx] (M : ℕ) (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2)
    (hdiff : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε i z t)) 0 ∧
      DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε j (φ i j z) t)) 0) ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε j (φ i j z) t)) 0))
    (ha₁ : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect { L with density := d₁ } ε i j z q) 0)
    (ha₂ : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect { L with density := d₂ } ε i j z q) 0) :
    jetTrunc M (fun ε =>
        finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z q) =
      jetTrunc M (fun ε => finiteSourceOpticalDefect { L with density := d₁ } ε i j z q) +
        jetTrunc M (fun ε => finiteSourceOpticalDefect { L with density := d₂ } ε i j z q) := by
  have hev : (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => d₁ e x + d₂ e x } ε i j z q) =ᶠ[𝓝 0]
      (fun ε => finiteSourceOpticalDefect { L with density := d₁ } ε i j z q +
        finiteSourceOpticalDefect { L with density := d₂ } ε i j z q) :=
    hdiff.mono fun ε ⟨h₁i, h₂i, h₁j, h₂j⟩ =>
      congrFun (ft13_defect_density_add_at L d₁ d₂ ε i j z h₁i h₂i h₁j h₂j) q
  rw [ft13_jetTrunc_congr M hev]
  exact (C_6_jet_trunc_ring_hom M _ _ ha₁ ha₂).1

/-- Highest-order density perturbation `ε^(N+1) f(x)` produces `flatDefect(f) • ε^(N+1)`. -/
private theorem ft13_defect_jetTrunc_mul_pow [FT13DefectConstCtx] (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2)
    (hdiff : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0))
    (ha : AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0) :
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => e ^ (N + 1) * f x } ε i j z q) =
      finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q •
        highestGenerator N := by
  have hev : (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => e ^ (N + 1) * f x } ε i j z q) =ᶠ[𝓝 0]
      (fun ε => ε ^ (N + 1) *
        finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) :=
    hdiff.mono fun ε ⟨hi, hj⟩ =>
      congrFun (ft13_defect_density_smul_at L (fun e => e ^ (N + 1)) (fun _ x => f x) ε i j z hi hj) q
  rw [ft13_jetTrunc_congr (N + 1) hev]
  exact ft13_jetTrunc_mul_highest N _ ha

/-- Shifting `L.density` by `+ ε^(N+1) f(x)` shifts the `(N + 1)`-jet optical defect by
`flatDefect(f) • highestGenerator N`. -/
private theorem ft13_defect_jetTrunc_shift [FT13DefectConstCtx] (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2)
    (hdiffL : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0))
    (hdiffF : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0))
    (haL : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0)
    (haF : AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0) :
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) =
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q) +
        finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q •
          highestGenerator N := by
  have hdiffPF : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => ε ^ (N + 1) * f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => ε ^ (N + 1) * f (L.rayPoint ε j (φ i j z) t)) 0) :=
    hdiffF.mono fun ε ⟨hi, hj⟩ => by
      refine ⟨hi.const_mul (ε ^ (N + 1)), ?_⟩
      rcases hr : L.raw ε with ⟨_, _, φ, _, _, _, _, _, _, _, _⟩
      rw [hr] at hj
      exact hj.const_mul (ε ^ (N + 1))
  have haPF : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect
      { L with density := fun e x => e ^ (N + 1) * f x } ε i j z q) 0 := by
    have hev : (fun ε => finiteSourceOpticalDefect
          { L with density := fun e x => e ^ (N + 1) * f x } ε i j z q) =ᶠ[𝓝 0]
        (fun ε => ε ^ (N + 1) *
          finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) :=
      hdiffF.mono fun ε ⟨hi, hj⟩ =>
        congrFun (ft13_defect_density_smul_at L (fun e => e ^ (N + 1)) (fun _ x => f x) ε i j z hi hj) q
    have hprod : AnalyticAt ℂ (fun ε => ε ^ (N + 1) *
        finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0 :=
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (N + 1)).mul haF
    exact hprod.congr hev.symm
  have hadd := ft13_defect_jetTrunc_add (N + 1) L L.density (fun e x => e ^ (N + 1) * f x) i j z q
    (hdiffL.and hdiffPF |>.mono fun ε ⟨⟨hLi, hLj⟩, ⟨hFi, hFj⟩⟩ => ⟨hLi, hFi, hLj, hFj⟩)
    haL haPF
  rw [hadd, ft13_defect_jetTrunc_mul_pow N L f i j z q hdiffF haF]

/-- S-5 defect cancellation: if `L`'s `(N + 1)`-jet optical defect is `c • highestGenerator N`
and `f` has flat optical defect `-c`, shifting `L.density` by `+ ε^(N+1) f(x)` cancels the
`(N + 1)`-jet optical defect to `0`. -/
private theorem ft13_defect_jetTrunc_cancel [FT13DefectConstCtx] (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2) (c : ℂ)
    (hdiffL : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0))
    (hdiffF : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0))
    (haL : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0)
    (haF : AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0)
    (hLtop : jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q) =
      c • highestGenerator N)
    (hFflat : finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = -c) :
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) = 0 := by
  rw [ft13_defect_jetTrunc_shift N L f i j z q hdiffL hdiffF haL haF, hLtop, hFflat, neg_smul,
    add_neg_cancel]

/-- S-6 defect invariance: if `f` has zero flat (`ε = 0`) optical defect, shifting `L.density`
by `+ ε^(N+1) f(x)` leaves the `(N + 1)`-jet optical defect unchanged. -/
private theorem ft13_defect_jetTrunc_invariant [FT13DefectConstCtx] (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2)
    (hdiffL : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0))
    (hdiffF : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0))
    (haL : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0)
    (haF : AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0)
    (hF0 : finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = 0) :
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) =
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q) := by
  rw [ft13_defect_jetTrunc_shift N L f i j z q hdiffL hdiffF haL haF, hF0, zero_smul, add_zero]

/-! ### Part 3: Flat (`ε = 0`) optical defect of affine functions and the global kernel -/

/-- Any function `f` differentiable at the hit point and affine along the flat source ray near
`0` and `τ` has identically zero flat (`ε = 0`) optical defect whenever the flat fundamental
matrix is `!![1, τ; 0, 1]` and the target ray hits at `τ` with velocity scaling `c`. -/
private theorem ft13_flat_defect_affine_zero (L : RawSourceOpticalLift) (f : MPt → ℂ)
    (i j : K5Chart) (z : P9Pt) (A B : ℂ)
    (hF : L.fundamental 0 i (L.hitTime 0 i j z) z = !![1, L.hitTime 0 i j z; 0, 1])
    (hA0 : (fun t => f (L.rayPoint 0 i z t)) =ᶠ[𝓝 0] fun t => A + B * t)
    (hAτ : (fun t => f (L.rayPoint 0 i z t)) =ᶠ[𝓝 (L.hitTime 0 i j z)] fun t => A + B * t)
    (hf : DifferentiableAt ℂ f (L.rayPoint 0 i z (L.hitTime 0 i j z)))
    (hri : DifferentiableAt ℂ (L.rayPoint 0 i z) (L.hitTime 0 i j z))
    (hhit : match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        L.rayPoint 0 j (φ i j z) 0 = L.rayPoint 0 i z (L.hitTime 0 i j z))
    (hrj : match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (L.rayPoint 0 j (φ i j z)) 0)
    (hvel : match L.raw 0 with
      | (_, _, φ, _, c, _, _, _, _, _, _) =>
        deriv (L.rayPoint 0 j (φ i j z)) 0 =
          c i j z • deriv (L.rayPoint 0 i z) (L.hitTime 0 i j z)) :
    ∀ q : Fin 2, finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = 0 := by
  set τ := L.hitTime 0 i j z
  have hlin0 : HasDerivAt (fun t : ℂ => A + B * t) B 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul B).const_add A
  have h0_val : f (L.rayPoint 0 i z 0) = A := by
    simpa using hA0.self_of_nhds
  have h0_der : deriv (fun t => f (L.rayPoint 0 i z t)) 0 = B :=
    (hlin0.congr_of_eventuallyEq hA0).deriv
  have hlinτ : HasDerivAt (fun t : ℂ => A + B * t) B τ := by
    simpa using ((hasDerivAt_id' τ).const_mul B).const_add A
  have hτ1 : HasDerivAt (f ∘ L.rayPoint 0 i z) B τ :=
    hlinτ.congr_of_eventuallyEq hAτ
  have hτ2 : HasDerivAt (f ∘ L.rayPoint 0 i z)
      (fderiv ℂ f (L.rayPoint 0 i z τ) (deriv (L.rayPoint 0 i z) τ)) τ :=
    hf.hasFDerivAt.comp_hasDerivAt τ hri.hasDerivAt
  have hfd : fderiv ℂ f (L.rayPoint 0 i z τ) (deriv (L.rayPoint 0 i z) τ) = B :=
    hτ2.unique hτ1
  intro q
  unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
  rcases hr : L.raw 0 with ⟨x1, x2, φ, x4, c, x6, x7, x8, x9, x10, x11⟩
  rw [hr] at hhit hrj hvel
  have hj_val : f (L.rayPoint 0 j (φ i j z) 0) = A + B * τ := by
    rw [hhit]
    exact hAτ.self_of_nhds
  have hfj : HasFDerivAt f (fderiv ℂ f (L.rayPoint 0 i z τ)) (L.rayPoint 0 j (φ i j z) 0) := by
    rw [hhit]
    exact hf.hasFDerivAt
  have hj_der : deriv (fun t => f (L.rayPoint 0 j (φ i j z) t)) 0 = c i j z * B := by
    have hcomp := hfj.comp_hasDerivAt 0 hrj.hasDerivAt
    change deriv (f ∘ L.rayPoint 0 j (φ i j z)) 0 = c i j z * B
    rw [hcomp.deriv, hvel, map_smul, smul_eq_mul, hfd]
  change (finiteSourceState { L with density := fun _ x => f x } 0 j (φ i j z) -
    (!![1, 0; 0, c i j z] * L.fundamental 0 i τ z).mulVec
      (finiteSourceState { L with density := fun _ x => f x } 0 i z)) q = 0
  unfold finiteSourceState opticalCauchyJet
  rw [hF]
  fin_cases q
  · simp [Function.comp_def, h0_val, h0_der, hj_val, hj_der]
  · simp [Function.comp_def, h0_val, h0_der, hj_val, hj_der]
    ring

private theorem ft13_metricPair_eq_sum (u v : MPt) :
    metricPair FixedTangent.metric u v =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * v b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem ft13_metricPair_symm (u v : MPt) :
    metricPair FixedTangent.metric u v = metricPair FixedTangent.metric v u := by
  rw [ft13_metricPair_eq_sum, ft13_metricPair_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [FixedTangent.metric_symmetric b a]
  ring

private theorem ft13_metricPair_line (x₀ k : MPt) (t : ℂ) :
    metricPair FixedTangent.metric (x₀ + t • k) (x₀ + t • k) =
      metricPair FixedTangent.metric x₀ x₀ +
        2 * metricPair FixedTangent.metric x₀ k * t +
        metricPair FixedTangent.metric k k * t ^ 2 := by
  rw [ft13_metricPair_eq_sum, ft13_metricPair_eq_sum, ft13_metricPair_eq_sum,
    ft13_metricPair_eq_sum]
  have hsplit : ∀ a b : Index,
      FixedTangent.metric a b * (x₀ + t • k) a * (x₀ + t • k) b =
        FixedTangent.metric a b * x₀ a * x₀ b +
          (FixedTangent.metric a b * x₀ a * k b + FixedTangent.metric a b * k a * x₀ b) * t +
          FixedTangent.metric a b * k a * k b * t ^ 2 := fun a b => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcross : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * x₀ b) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x₀ a * k b := by
    rw [← ft13_metricPair_eq_sum, ← ft13_metricPair_eq_sum, ft13_metricPair_symm]
  rw [hcross]
  ring

/-- Global-kernel functions `f(x) = c₀ + ∑ c₁ a x a + c₂ η(x, x)` have zero flat (`ε = 0`)
optical defect along any flat null ray `x₀ + t • k` (`η(k, k) = 0`). -/
private theorem ft13_flat_defect_globalKernel_zero (L : RawSourceOpticalLift)
    (c₀ : ℂ) (c₁ : Index → ℂ) (c₂ : ℂ) (i j : K5Chart) (z : P9Pt) (x₀ k : MPt)
    (hk : metricPair FixedTangent.metric k k = 0)
    (hF : L.fundamental 0 i (L.hitTime 0 i j z) z = !![1, L.hitTime 0 i j z; 0, 1])
    (hray0 : L.rayPoint 0 i z =ᶠ[𝓝 0] fun t => x₀ + t • k)
    (hrayτ : L.rayPoint 0 i z =ᶠ[𝓝 (L.hitTime 0 i j z)] fun t => x₀ + t • k)
    (hhit : match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        L.rayPoint 0 j (φ i j z) 0 = L.rayPoint 0 i z (L.hitTime 0 i j z))
    (hrj : match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (L.rayPoint 0 j (φ i j z)) 0)
    (hvel : match L.raw 0 with
      | (_, _, φ, _, c, _, _, _, _, _, _) =>
        deriv (L.rayPoint 0 j (φ i j z)) 0 =
          c i j z • deriv (L.rayPoint 0 i z) (L.hitTime 0 i j z)) :
    ∀ q : Fin 2, finiteSourceOpticalDefect
      { L with density := fun _ x =>
          c₀ + (∑ a : Index, c₁ a * x a) + c₂ * metricPair FixedTangent.metric x x } 0 i j z q = 0 := by
  let f : MPt → ℂ := fun x =>
    c₀ + (∑ a : Index, c₁ a * x a) + c₂ * metricPair FixedTangent.metric x x
  let A : ℂ := c₀ + (∑ a : Index, c₁ a * x₀ a) + c₂ * metricPair FixedTangent.metric x₀ x₀
  let B : ℂ := (∑ a : Index, c₁ a * k a) + 2 * c₂ * metricPair FixedTangent.metric x₀ k
  have hline : ∀ t : ℂ, f (x₀ + t • k) = A + B * t := fun t => by
    dsimp only [f, A, B]
    rw [ft13_metricPair_line, hk, zero_mul, add_zero]
    have hlin : (∑ a : Index, c₁ a * (x₀ + t • k) a) =
        (∑ a : Index, c₁ a * x₀ a) + (∑ a : Index, c₁ a * k a) * t := by
      have hterm : ∀ a : Index, c₁ a * (x₀ + t • k) a = c₁ a * x₀ a + (c₁ a * k a) * t := fun a => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hlin]
    ring
  have hf_diff : ∀ y : MPt, DifferentiableAt ℂ f y := fun y => by
    have h1 : DifferentiableAt ℂ (fun x : MPt => ∑ a : Index, c₁ a * x a) y :=
      DifferentiableAt.fun_sum fun a _ =>
        (differentiableAt_const (c₁ a)).mul ((differentiable_apply a).differentiableAt)
    have h2 : DifferentiableAt ℂ (fun x : MPt => metricPair FixedTangent.metric x x) y := by
      have heq : (fun x : MPt => metricPair FixedTangent.metric x x) =
          fun x : MPt => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x a * x b :=
        funext fun x => ft13_metricPair_eq_sum x x
      rw [heq]
      exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((differentiableAt_const (FixedTangent.metric a b)).mul
          ((differentiable_apply a).differentiableAt)).mul
          ((differentiable_apply b).differentiableAt)
    exact ((differentiableAt_const c₀).add h1).add ((differentiableAt_const c₂).mul h2)
  have hri : DifferentiableAt ℂ (L.rayPoint 0 i z) (L.hitTime 0 i j z) := by
    have hline_diff : DifferentiableAt ℂ (fun t : ℂ => x₀ + t • k) (L.hitTime 0 i j z) :=
      differentiableAt_pi.mpr fun a =>
        (differentiableAt_const (x₀ a)).add
          ((differentiableAt_id : DifferentiableAt ℂ (fun t : ℂ => t) _).mul
            (differentiableAt_const (k a)))
    exact hline_diff.congr_of_eventuallyEq hrayτ
  exact ft13_flat_defect_affine_zero L f i j z A B hF
    (hray0.mono fun t ht => by dsimp only at ht ⊢; rw [ht, hline t])
    (hrayτ.mono fun t ht => by dsimp only at ht ⊢; rw [ht, hline t])
    (hf_diff _) hri hhit hrj hvel

/-! ### Part 4: The quadratic polynomial `η(x, x)` and its Hessian / trace-free Hessian / Laplacian -/


/-- Evaluation of `ft13EtaQuadPoly` at `x` is `metricPair FixedTangent.metric x x`. -/
private theorem ft13_eval_etaQuadPoly (x : MPt) :
    MvPolynomial.eval x ft13EtaQuadPoly = metricPair FixedTangent.metric x x := by
  simp only [ft13EtaQuadPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    ft13_metricPair_eq_sum]

/-- `ft13EtaQuadPoly` is homogeneous of degree `2`. -/
private theorem ft13_etaQuadPoly_hom : ft13EtaQuadPoly ∈ d5Hom 2 := by
  refine Submodule.sum_mem (d5Hom 2) fun a _ => Submodule.sum_mem (d5Hom 2) fun b _ => ?_
  change (MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b : D5Poly).IsHomogeneous 2
  simpa using ((MvPolynomial.isHomogeneous_C Index (FixedTangent.metric a b)).mul
    (MvPolynomial.isHomogeneous_X ℂ a)).mul (MvPolynomial.isHomogeneous_X ℂ b)

private theorem ft13_pderiv_X (c a : Index) :
    MvPolynomial.pderiv c (MvPolynomial.X a : D5Poly) = if a = c then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.pderiv_monomial, Finsupp.single_apply]
  by_cases h : a = c
  · subst h
    simp
  · simp [h]

/-- First coordinate derivative of `ft13EtaQuadPoly`: `∂_c (η(x, x)) = 2 ∑ b, η_{cb} x^b`. -/
private theorem ft13_pderiv_etaQuadPoly (c : Index) :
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
    rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, ft13_pderiv_X, ft13_pderiv_X]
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

/-- `Hess(η(x, x)) = 2 η`. -/
private theorem ft13_hess_etaQuadPoly : d5Hess ft13EtaQuadPoly = d5EtaMul 2 := by
  funext a b
  show d5PD a (d5PD b ft13EtaQuadPoly) = FixedTangent.metric a b • (2 : D5Poly)
  rw [ft13_pderiv_etaQuadPoly b, map_smul, map_sum]
  have hterm : ∀ k : Index,
      d5PD a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) =
        if k = a then MvPolynomial.C (FixedTangent.metric b k) else 0 := by
    intro k
    change MvPolynomial.pderiv a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) = _
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, ft13_pderiv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    FixedTangent.metric_symmetric b a]
  rw [Algebra.smul_def, Algebra.smul_def]
  change MvPolynomial.C (2 : ℂ) * MvPolynomial.C (FixedTangent.metric a b) =
    MvPolynomial.C (FixedTangent.metric a b) * (2 : D5Poly)
  have h2 : (2 : D5Poly) = MvPolynomial.C (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  rw [h2, mul_comm]

/-- `Hess₀(η(x, x)) = 0`. -/
private theorem ft13_hess0_etaQuadPoly : d5Hess0 ft13EtaQuadPoly = 0 := by
  show d5TF (d5Hess ft13EtaQuadPoly) = 0
  rw [ft13_hess_etaQuadPoly]
  exact ft12_tf_etaMul 2

/-- `Δ(η(x, x)) = 8`. -/
private theorem ft13_lap_etaQuadPoly : d5Lap ft13EtaQuadPoly = 8 := by
  show d5Trace (d5Hess ft13EtaQuadPoly) = 8
  rw [ft13_hess_etaQuadPoly]
  have htr : ∑ a : Index, ∑ b : Index,
      FixedTangent.metricInverse a b * FixedTangent.metric a b = (4 : ℂ) := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
      FixedTangent.metric, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]
  have hev : ∀ a b, d5Ev2 a b (d5EtaMul (2 : D5Poly)) = FixedTangent.metric a b • (2 : D5Poly) :=
    fun _ _ => rfl
  simp only [d5Trace, LinearMap.sum_apply, LinearMap.smul_apply, hev, smul_smul,
    ← Finset.sum_smul, htr]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  ring


@[expose] public section

theorem S_5_ft13_defect_and_constant_v1_v1
    (h1 : T_5_jet_coeff_basic)
    (h2 : T_6_jet_coeff_trunc_formula)
    (h3 : T_6_jet_trunc_lift)
    (h4 : T_6_jet_trunc_residue)
    (h5 : T_6_jet_trunc_ring_hom) :
    T_5_ft13_defect_and_constant_v1 := by
  have : FT13DefectConstCtx := ⟨h1, h2, h3, h4, h5⟩
  exact ⟨
    ft12_defect_density_add,
    ft12_defect_density_smul,
    ft12_tf_etaMul,
    ft13_highestGenerator_mul,
    ft13_jetTrunc_id,
    ft13_jetTrunc_pow,
    ft13_jetTrunc_pow_highest,
    ft13_jetTrunc_mul_highest,
    ft13_defect_density_add_at,
    ft13_defect_density_smul_at,
    ft13_defect_jetTrunc_add,
    ft13_defect_jetTrunc_mul_pow,
    ft13_defect_jetTrunc_shift,
    ft13_defect_jetTrunc_cancel,
    ft13_defect_jetTrunc_invariant,
    ft13_flat_defect_affine_zero,
    ft13_flat_defect_globalKernel_zero,
    ft13_eval_etaQuadPoly,
    ft13_etaQuadPoly_hom,
    ft13_pderiv_etaQuadPoly,
    ft13_hess_etaQuadPoly,
    ft13_hess0_etaQuadPoly,
    ft13_lap_etaQuadPoly⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
