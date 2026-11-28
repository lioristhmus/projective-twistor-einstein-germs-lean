module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQQuantitativeAllRanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQFullInputGeometricBounds

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs
open NormalizedSpencerCoefficientRecurrence NormalizedQDegreeWeight
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQQuantitativeAllRanks ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open FullTensorHermitianNorm ABCRawRestoration
open scoped BigOperators

/-- The ACTUAL homogeneous ordered input types satisfy the original
ABC norm theorem's physical valence condition,including scalar correction. -/
theorem input_valence_budget {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3) :
    (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) ≤ (r + 4) + r + 4 := by
  have hv := input_valence_orders z
  omega

/-- Actual positive Q coefficient,at ALL independent full tensor inputs,
with the ORIGINAL full Hermitian output norm and input norm product. -/
theorem positive_full_input_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    ‖outerTensor (r + 5) (r + 1) (fun ab => positiveCoefficient z (r + 1) V ab)‖ ≤
      (baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
        ((r + 1).factorial : ℝ) / factorialWeight z) *
          ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i) := by
  obtain ⟨E, he, hgamma⟩ := NormalizedQQuantitativeAllRanks.positive_all_ranks z r
  have hn := norm_assemble_le_gamma (r + 1) E (input_valence_budget z r hw) V
  rw [he V] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hgamma
    (Finset.prod_nonneg (fun i _ => fullNorm_nonneg (leftValence (z i)) (rightValence (z i)) (V i))))

/-- Negative physical chirality keeps its actual unprimed/primed swap;
the SAME structural constants and original full-input norm product apply. -/
theorem negative_full_input_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    ‖outerTensor (r + 1) (r + 5) (fun ab => negativeCoefficient z (r + 1) V ab)‖ ≤
      (baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
        ((r + 1).factorial : ℝ) / factorialWeight z) *
          ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i) := by
  obtain ⟨E, he, hgamma⟩ := NormalizedQQuantitativeAllRanks.negative_all_ranks z r
  have hv : (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) ≤ r + (r + 4) + 4 := by
    have h := input_valence_budget z r hw
    omega
  have hn := norm_assemble_le_gamma (r + 1) E hv V
  rw [he V] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hgamma
    (Finset.prod_nonneg (fun i _ => fullNorm_nonneg (leftValence (z i)) (rightValence (z i)) (V i))))

end ProjectiveTwistorEinsteinGerms.NormalizedQFullInputGeometricBounds
end
