module

public import ProjectiveTwistorEinsteinGerms.Analysis.ComplexScalarPDEUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTensorNormalMajorants

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open BivariateScalarTaylor BivariateTaylorConvergence ComplexScalarPDEUniqueness
open scoped BigOperators NNReal

theorem actual_coefficient_norm (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (k r : ℕ) :
    ‖actualCoefficient A M R k r‖ = scalarCoefficients A M R k r := by
  rw [actual_coefficient_eq_scalar A M R hM hR,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scalarCoefficients_nonneg A M R hA hM hR.le k r)]

/-- Actual scalar analyticity gives summability of the SAME nonnegative constructed coefficients. -/
theorem scalar_absolute_weights (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ ∀ s t : ℝ≥0, s+t < radius →
      Summable (fun u : ℕ × ℕ => scalarCoefficients A M R u.1 u.2*(s : ℝ)^u.1*(t : ℝ)^u.2) := by
  obtain ⟨radius,hradius,hexp,_hnormal⟩ := actual_double_series_and_normal_majorants A M R
  refine ⟨radius,hradius,?_⟩
  intro s t hst
  have hreal : (s : ℝ)+(t : ℝ) < (radius : ℝ) := by exact_mod_cast hst
  have hsmall : ‖(s : ℂ)‖+‖(t : ℂ)‖ < (radius : ℝ) := by simpa using hreal
  have hs := (hexp (s : ℂ) (t : ℂ) hsmall).1
  simpa [norm_mul,norm_pow,actual_coefficient_norm A M R hA hM hR] using hs

/-- The normalization is EXACTLY the manuscript weight and full Hermitian grouped norm. -/
theorem weight_groupedNorm (t : ℝ) (r : ℕ) (V : GroupedInput r) :
    weight t r*groupedNorm r V = normalized r V*t^r := by
  unfold weight normalized
  ring

/-- Radius and majorant are chosen from A,M,R BEFORE every original admissible input. -/
theorem uniform_original_tensor_normal_majorants (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ (radius : ℝ) ≤ R ∧
      ∀ s t : ℝ≥0, s+t < radius →
        ∃ b : ℕ × ℕ → ℝ, Summable b ∧
        ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
          familyNorm R X0 ≤ M →
        Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*
          (s : ℝ)^u.1*(t : ℝ)^u.2) ∧
          ∀ tau z : ℂ, ‖tau‖ ≤ (s : ℝ) → ‖z‖ ≤ (t : ℝ) → ∀ k r : ℕ,
            normalized r (tensorCoefficients a X0 k r)*‖tau‖^k*‖z‖^r ≤ b (k,r) := by
  obtain ⟨rho,hrho,hscalar⟩ := scalar_absolute_weights A M R hA hM hR
  let radius : ℝ≥0 := min rho ⟨R,hR.le⟩
  have hradius : 0 < radius := lt_min hrho (by exact_mod_cast hR)
  have hcoef := scalarCoefficients_nonneg A M R hA hM hR.le
  refine ⟨radius,hradius,?_,?_⟩
  · exact_mod_cast (min_le_right rho (⟨R,hR.le⟩ : ℝ≥0))
  · intro s t hst
    let b : ℕ × ℕ → ℝ := fun u => scalarCoefficients A M R u.1 u.2*(s : ℝ)^u.1*(t : ℝ)^u.2
    have hb : Summable b := hscalar s t (hst.trans_le (min_le_left rho _))
    refine ⟨b,hb,?_⟩
    intro a X0 ha hX hMX
    have hmajor := tensorCoefficients_majorized a A M R ha hR X0 hX hMX
    have hpoint : ∀ tau z : ℂ, ‖tau‖ ≤ (s : ℝ) → ‖z‖ ≤ (t : ℝ) → ∀ k r : ℕ,
        normalized r (tensorCoefficients a X0 k r)*‖tau‖^k*‖z‖^r ≤ b (k,r) := by
      intro tau z htau hz k r
      have hc := hcoef k r
      calc
        _ ≤ scalarCoefficients A M R k r*‖tau‖^k*‖z‖^r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hmajor k r) (pow_nonneg (norm_nonneg tau) k))
            (pow_nonneg (norm_nonneg z) r)
        _ ≤ b (k,r) := by
          dsimp [b]
          gcongr
    have hbound : ∀ u : ℕ × ℕ,
        normalized u.2 (tensorCoefficients a X0 u.1 u.2)*(s : ℝ)^u.1*(t : ℝ)^u.2 ≤ b u := by
      intro u
      simpa using hpoint (s : ℂ) (t : ℂ) (by simp) (by simp) u.1 u.2
    have hs : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*
        (s : ℝ)^u.1*(t : ℝ)^u.2) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg
        (mul_nonneg (normalized_nonneg _ _) (pow_nonneg s.coe_nonneg _))
        (pow_nonneg t.coe_nonneg _)) hbound hb
    exact ⟨hs,hpoint⟩

theorem original_tensor_normal_majorants (a : EuclideanSpace ℂ Index) (A M R : ℝ)
    (ha : ‖a‖ ≤ A) (hR : 0 < R) (X0 : Family) (hX : SummableFamily R X0)
    (hM : familyNorm R X0 ≤ M) :
    ∃ radius : ℝ≥0, 0 < radius ∧ (radius : ℝ) ≤ R ∧
      ∀ s t : ℝ≥0, s+t < radius →
        Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*
          (s : ℝ)^u.1*(t : ℝ)^u.2) ∧
        ∃ b : ℕ × ℕ → ℝ, Summable b ∧
          ∀ tau z : ℂ, ‖tau‖ ≤ (s : ℝ) → ‖z‖ ≤ (t : ℝ) → ∀ k r : ℕ,
            normalized r (tensorCoefficients a X0 k r)*‖tau‖^k*‖z‖^r ≤ b (k,r) := by
  have hA : 0 ≤ A := (norm_nonneg a).trans ha
  have hM0 : 0 ≤ M := (tsum_nonneg (fun r => mul_nonneg (weight_nonneg R hR.le r)
    (groupedNorm_nonneg r (X0 r)))).trans hM
  obtain ⟨radius,hradius,hRR,hall⟩ := uniform_original_tensor_normal_majorants A M R hA hM0 hR
  refine ⟨radius,hradius,hRR,?_⟩
  intro s t hst
  obtain ⟨b,hb,hinput⟩ := hall s t hst
  rcases hinput a X0 ha hX hM with ⟨hs,hpoint⟩
  exact ⟨hs,b,hb,hpoint⟩

end ProjectiveTwistorEinsteinGerms.OriginalTensorNormalMajorants
