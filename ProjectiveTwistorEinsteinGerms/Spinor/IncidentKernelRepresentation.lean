module

public import ProjectiveTwistorEinsteinGerms.Spinor.EmbeddedHeadLeakage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.IncidentKernelRepresentation

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open NormalizedContractionDiagram ContractionOutputDegree ActualFirstOpening
open DiagramBlockEmbedding SelectedBlockEmbedding CrossEdgeSubstitution DiagramDerivativeWeights
open AtomicOutputTransport AtomicMassTransfer
open scoped BigOperators

theorem left_cross_mass_all {a b : ℕ} {p q : Fin b → ℕ} {K M : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) :
    FiniteAtomicMass.coefficientMass (AtomicCrossEdgeMass.leftRepresentation C s t i hi) ≤ 1 := by
  by_cases hk : 0 < K
  · exact AtomicCrossEdgeMass.leftRepresentation_mass_le C s t i hi hk
  · have hk0 : K = 0 := Nat.eq_zero_of_not_pos hk
    have hN : outputDegree C.left p = 0 := by rw [← actual_output_rank, C.left_output, hk0]
    have hw (j : Fin b) : weight C.left p j = 0 := by
      simp only [weight, hN, Nat.cast_zero, div_zero]
    have hz : AtomicCrossEdgeMass.leftRepresentation C s t i hi = 0 := by
      unfold AtomicCrossEdgeMass.leftRepresentation
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ available C.left p
      · simp only [AtomicCrossEdgeMass.leftTerm, dite_eq_left hj, hw, Complex.ofReal_zero, Finsupp.single_zero]
      · simp only [AtomicCrossEdgeMass.leftTerm, dite_eq_right hj]
    rw [hz, FiniteAtomicMass.coefficientMass_zero]
    norm_num

theorem right_cross_mass_all {a b : ℕ} {p q : Fin b → ℕ} {K M : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) :
    FiniteAtomicMass.coefficientMass (AtomicCrossEdgeMass.rightRepresentation C s t i hi) ≤ 1 := by
  by_cases hk : 0 < M
  · exact AtomicCrossEdgeMass.rightRepresentation_mass_le C s t i hi hk
  · have hk0 : M = 0 := Nat.eq_zero_of_not_pos hk
    have hN : outputDegree C.right q = 0 := by rw [← actual_output_rank, C.right_output, hk0]
    have hw (j : Fin b) : weight C.right q j = 0 := by
      simp only [weight, hN, Nat.cast_zero, div_zero]
    have hz : AtomicCrossEdgeMass.rightRepresentation C s t i hi = 0 := by
      unfold AtomicCrossEdgeMass.rightRepresentation
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ available C.right q
      · simp only [AtomicCrossEdgeMass.rightTerm, dite_eq_left hj, hw, Complex.ofReal_zero, Finsupp.single_zero]
      · simp only [AtomicCrossEdgeMass.rightTerm, dite_eq_right hj]
    rw [hz, FiniteAtomicMass.coefficientMass_zero]
    norm_num

theorem left_cross_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i)
    (hL : (∑ j, s j) + K = n + 2) (hR : (∑ j, t j) + M = m) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            leftKernel s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i K
              (jointDiagonal K M (atomMap C (innerInputs s t p q U))) := by
  have hL' : ((∑ j, s j) + K) - 2 = n := by omega
  let R₀ := AtomicCrossEdgeMass.leftRepresentation C s t i hi
  refine ⟨transportRep hL' hR R₀,
    (transportRep_mass_le hL' hR R₀).trans (left_cross_mass_all C s t i hi), ?_⟩
  intro U
  exact (transportRep_eval hL' hR U R₀).trans
    (AtomicCrossEdgeMass.leftRepresentation_eval s t p q K M i hi U C)

theorem right_cross_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i)
    (hL : (∑ j, s j) + K = n) (hR : (∑ j, t j) + M = m + 2) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            rightKernel s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i M
              (jointDiagonal K M (atomMap C (innerInputs s t p q U))) := by
  have hR' : ((∑ j, t j) + M) - 2 = m := by omega
  let R₀ := AtomicCrossEdgeMass.rightRepresentation C s t i hi
  refine ⟨transportRep hL hR' R₀,
    (transportRep_mass_le hL hR' R₀).trans (right_cross_mass_all C s t i hi), ?_⟩
  intro U
  exact (transportRep_eval hL hR' U R₀).trans
    (AtomicCrossEdgeMass.rightRepresentation_eval s t p q K M i hi U C)

private theorem combined_cost {ι : Type*} (R H : ι →₀ ℂ) (n k : ℕ)
    (hR : FiniteAtomicMass.coefficientMass R ≤ 1)
    (hH : FiniteAtomicMass.coefficientMass H ≤ 1 / ((n + 2 : ℕ) : ℝ)) :
    FiniteAtomicMass.coefficientMass
      (((-((n + 1 : ℕ) : ℂ)⁻¹) * ((k : ℂ) / ((k + 1 : ℕ) : ℂ))) • R +
        ((k + 1 : ℕ) : ℂ)⁻¹ • H) ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hr : ‖(k : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.le_succ k
  have hs : ‖((k + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast, ← one_div]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hz : ‖-((n + 1 : ℕ) : ℂ)⁻¹‖ = 1 / ((n + 1 : ℕ) : ℝ) := by
    simp only [norm_neg, norm_inv, Complex.norm_natCast, one_div]
  have h₀ : FiniteAtomicMass.coefficientMass
      (((-((n + 1 : ℕ) : ℂ)⁻¹) * ((k : ℂ) / ((k + 1 : ℕ) : ℂ))) • R) ≤
        1 / ((n + 1 : ℕ) : ℝ) := by
    rw [FiniteAtomicMass.coefficientMass_smul]
    calc
      _ ≤ ‖(-((n + 1 : ℕ) : ℂ)⁻¹) * ((k : ℂ) / ((k + 1 : ℕ) : ℂ))‖ * 1 :=
        mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = ‖-((n + 1 : ℕ) : ℂ)⁻¹‖ * ‖(k : ℂ) / ((k + 1 : ℕ) : ℂ)‖ := by rw [mul_one, norm_mul]
      _ ≤ ‖-((n + 1 : ℕ) : ℂ)⁻¹‖ * 1 := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = _ := by rw [mul_one, hz]
  have h₁ : FiniteAtomicMass.coefficientMass (((k + 1 : ℕ) : ℂ)⁻¹ • H) ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [FiniteAtomicMass.coefficientMass_smul]
    calc
      _ ≤ ‖((k + 1 : ℕ) : ℂ)⁻¹‖ * (1 / ((n + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
      _ ≤ 1 * (1 / ((n + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.le_succ (n + 1)
  exact (FiniteAtomicMass.coefficientMass_add_le _ _).trans
    ((add_le_add h₀ h₁).trans_eq (by ring))

private theorem strip_algebra (l : (SpinIndex → BiPoly) →ₗ[ℂ] BiPoly)
    (D L H : SpinIndex → BiPoly) (X : BiPoly) (r s z : ℂ)
    (hD : D = r • L + s • H) (hL : l L = X) :
    (z * r) • X + s • (z • l H) = z • l D := by
  rw [hD, map_add, map_smul, map_smul, hL]
  simp only [smul_add, smul_smul]
  rw [mul_comm s z]

/-- The actual external-first incident raw-lower kernel, including K=0,
has an ORIGINAL finite target representation with cost <=2/N. -/
theorem left_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i)
    (hL : (∑ j, s j) + K = n + 2) (hR : (∑ j, t j) + M = m) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 2 / ((n + 1 : ℕ) : ℝ) ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            -((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1)
              (fun c => leftKernel s t
                (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i (K + 1)
                (lowerLeft (jointDiagonal K M (atomMap C (innerInputs s t p q U))) c)) := by
  obtain ⟨R, hR₀, hR₁⟩ := left_cross_exists C s t i hi hL hR
  obtain ⟨H, hH₀, hH₁⟩ := EmbeddedHeadLeakage.left_exists C s t i (s i - 1) (by omega) hL hR
  refine ⟨((-((n + 1 : ℕ) : ℂ)⁻¹) * ((K : ℂ) / ((K + 1 : ℕ) : ℂ))) • R +
    ((K + 1 : ℕ) : ℂ)⁻¹ • H, combined_cost R H n K hR₀ hH₀, ?_⟩
  intro U
  let F := fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)
  let G := atomMap C (innerInputs s t p q U)
  have hstrip : stripLeft (n + 1) (fun c => lowerLeft (leftKernel s t F i K (jointDiagonal K M G)) c) =
      leftKernel s t F i K (jointDiagonal K M G) := by
    have he := hR₁ U
    change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ n m R U) = _ at he
    simpa only [he] using UnhitLowerSubstitution.strip_left_lower n m
      (FixedValenceDiagram.synthesis _ _ n m R U)
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hR₁ U, hH₁ U]
  exact strip_algebra (stripLeft (n + 1)) _ _ _ _ _ _ _
    (IncidentLowerKernel.left_family s t F i K M G) hstrip

theorem right_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i)
    (hL : (∑ j, s j) + K = n) (hR : (∑ j, t j) + M = m + 2) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 2 / ((m + 1 : ℕ) : ℝ) ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            -((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1)
              (fun c => rightKernel s t
                (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i (M + 1)
                (lowerRight (jointDiagonal K M (atomMap C (innerInputs s t p q U))) c)) := by
  obtain ⟨R, hR₀, hR₁⟩ := right_cross_exists C s t i hi hL hR
  obtain ⟨H, hH₀, hH₁⟩ := EmbeddedHeadLeakage.right_exists C s t i (t i - 1) (by omega) hL hR
  refine ⟨((-((m + 1 : ℕ) : ℂ)⁻¹) * ((M : ℂ) / ((M + 1 : ℕ) : ℂ))) • R +
    ((M + 1 : ℕ) : ℂ)⁻¹ • H, combined_cost R H m M hR₀ hH₀, ?_⟩
  intro U
  let F := fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)
  let G := atomMap C (innerInputs s t p q U)
  have hstrip : stripRight (m + 1) (fun c => lowerRight (rightKernel s t F i M (jointDiagonal K M G)) c) =
      rightKernel s t F i M (jointDiagonal K M G) := by
    have he := hR₁ U
    change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ n m R U) = _ at he
    simpa only [he] using UnhitLowerSubstitution.strip_right_lower n m
      (FixedValenceDiagram.synthesis _ _ n m R U)
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hR₁ U, hH₁ U]
  exact strip_algebra (stripRight (m + 1)) _ _ _ _ _ _ _
    (IncidentLowerKernel.right_family s t F i K M G) hstrip

end ProjectiveTwistorEinsteinGerms.IncidentKernelRepresentation
end
