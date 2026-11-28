module

public import ProjectiveTwistorEinsteinGerms.Spinor.FixedValenceOpeningAtoms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicOpeningMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open NormalizedContractionDiagram
open ActualDiagramMultilinear TensorAverageAdjoint BiTensorDiagonal ActualFirstOpening
open ActualPrimedOpening ActualPrimedReplacement BiOpeningAlgebra BiSpinSwap
open AtomicShiftObservation AtomicRepresentationTransport FixedValenceOpeningAtoms
open scoped BigOperators

abbrev LeftTests {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k : ℕ) :=
  (∀ i, MixedInput ℂ (p i) (q i)) × MixedInput ℂ k (q v)

abbrev RightTests {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k : ℕ) :=
  (∀ i, MixedInput ℂ (p i) (q i)) × MixedInput ℂ (p v) k

def leftObservation {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (uw : LeftTests p q v k) : CoefficientMap (Function.update p v k) q (N + 1) M →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ (replaceInputFamily p q uw.1 v k uw.2)

def rightObservation {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (uw : RightTests p q v k) : CoefficientMap p (Function.update q v k) N (M + 1) →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ (replaceInputFamilyRight p q uw.1 v k uw.2)

def leftFamily {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (hp : p v = k + 1) (uw : LeftTests p q v k) :
    CoefficientMap p q N M →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B c := jointDiagonal N M (B (lowerReplacement p q uw.1 v k hp uw.2 c))
  map_add' B C := by funext c; exact joint_add N M _ _
  map_smul' z B := by funext c; exact joint_smul N M z _

def rightFamily {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (hq : q v = k + 1) (uw : RightTests p q v k) :
    CoefficientMap p q N M →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B c := jointDiagonal N M (B (lowerReplacementRight p q uw.1 v k hq uw.2 c))
  map_add' B C := by funext c; exact joint_add N M _ _
  map_smul' z B := by funext c; exact joint_smul N M z _

/-- The actual chosen-input raw lower followed by coefficient-one output
contraction. This is the unhit-cancelled source operation of the paper. -/
def leftSource {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (hp : p v = k + 1) (uw : LeftTests p q v k) : CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  contractLeftLinear.comp (leftFamily p q N M v k hp uw)

def rightSource {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) (v : Fin a) (k : ℕ)
    (hq : q v = k + 1) (uw : RightTests p q v k) : CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  contractRightLinear.comp (rightFamily p q N M v k hq uw)

theorem leftObservation_separates {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ)
    (v : Fin a) (k : ℕ) (B C : CoefficientMap (Function.update p v k) q (N + 1) M)
    (h : ∀ uw, leftObservation p q N M v k uw B = leftObservation p q N M v k uw C) : B = C := by
  apply MultilinearMap.ext
  intro V
  obtain ⟨U, W, hr⟩ := replacementLeft_surjective p q v k V
  apply joint_diagonal_injective (N + 1) M
  have he := h (U, W)
  change jointDiagonal (N + 1) M (B (replaceInputFamily p q U v k W)) =
    jointDiagonal (N + 1) M (C (replaceInputFamily p q U v k W)) at he
  rwa [hr] at he

theorem rightObservation_separates {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ)
    (v : Fin a) (k : ℕ) (B C : CoefficientMap p (Function.update q v k) N (M + 1))
    (h : ∀ uw, rightObservation p q N M v k uw B = rightObservation p q N M v k uw C) : B = C := by
  apply MultilinearMap.ext
  intro V
  obtain ⟨U, W, hr⟩ := replacementRight_surjective p q v k V
  apply joint_diagonal_injective N (M + 1)
  have he := h (U, W)
  change jointDiagonal N (M + 1) (B (replaceInputFamilyRight p q U v k W)) =
    jointDiagonal N (M + 1) (C (replaceInputFamilyRight p q U v k W)) at he
  rwa [hr] at he

theorem left_atom_eval {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (uw : LeftTests p q v k) (A : Atom p q N M) :
    leftObservation p q N M v k uw
      (FiniteAtomicMass.synthesis (atomMap (p := Function.update p v k) (q := q)
        (n := N + 1) (m := M)) (leftRepresentation A v k hp)) =
      leftSource p q N M v k hp uw (atomMap A) := by
  change jointDiagonal (N + 1) M
    (FixedValenceDiagram.synthesis _ _ _ _ (leftRepresentation A v k hp)
      (replaceInputFamily p q uw.1 v k uw.2)) =
    contractLeft (fun c => jointDiagonal N M (atomMap A (lowerReplacement p q uw.1 v k hp uw.2 c)))
  rw [leftRepresentation]
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [FixedValenceShiftAtoms.joint_finset_sum]
  simp only [joint_smul, openedLeftAt_joint]
  simp_rw [FixedValenceShiftAtoms.joint_atomMap]
  have h := actual_first_opening A.left A.right p q uw.1 v k uw.2 hp A.left_valid A.right_valid
  rw [← sum_get (incidentPorts A.left v) (fun t =>
    ContractionOpeningFormula.portSign t • openedAtVertex A.left A.right p q uw.1 v k uw.2 t),
    Finset.smul_sum] at h
  simpa only [coefficient, smul_smul] using h.symm

theorem right_atom_eval {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (uw : RightTests p q v k) (A : Atom p q N M) :
    rightObservation p q N M v k uw
      (FiniteAtomicMass.synthesis (atomMap (p := p) (q := Function.update q v k)
        (n := N) (m := M + 1)) (rightRepresentation A v k hq)) =
      rightSource p q N M v k hq uw (atomMap A) := by
  change jointDiagonal N (M + 1)
    (FixedValenceDiagram.synthesis _ _ _ _ (rightRepresentation A v k hq)
      (replaceInputFamilyRight p q uw.1 v k uw.2)) =
    contractRight (fun c => jointDiagonal N M (atomMap A (lowerReplacementRight p q uw.1 v k hq uw.2 c)))
  rw [rightRepresentation]
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [FixedValenceShiftAtoms.joint_finset_sum]
  simp only [joint_smul, openedRightAt_joint]
  simp_rw [FixedValenceShiftAtoms.joint_atomMap]
  have h := actual_first_opening_primed A.left A.right p q uw.1 v k uw.2 hq A.left_valid A.right_valid
  rw [← sum_get (incidentPorts A.right v) (fun t =>
    ContractionOpeningFormula.portSign t • openedAtVertexRight A.left A.right p q uw.1 v k uw.2 t),
    Finset.smul_sum] at h
  simpa only [coefficient, smul_smul] using h.symm

/-- Original infimum over every finite atom representation. The edge
constant is fixed by valence, not introduced as a new atom restriction. -/
theorem openingLeft_mass_le {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (B : diagramSpan p q N M)
    (T : diagramSpan (Function.update p v k) q (N + 1) M)
    (h : ∀ uw, leftObservation p q N M v k uw T.val = leftSource p q N M v k hp uw B.val) :
    atomicMass T ≤ ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hb := mass_transfer_of_eval
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := Function.update p v k) (q := q) (n := N + 1) (m := M))
    (fun A => leftRepresentation A v k hp)
    (leftObservation p q N M v k) (leftSource p q N M v k hp)
    (leftObservation_separates p q N M v k) (left_atom_eval v k hp)
    ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
    (fun A => leftRepresentation_mass_le A v k hp) B T h
  exact hb

theorem openingRight_mass_le {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (B : diagramSpan p q N M)
    (T : diagramSpan p (Function.update q v k) N (M + 1))
    (h : ∀ uw, rightObservation p q N M v k uw T.val = rightSource p q N M v k hq uw B.val) :
    atomicMass T ≤ ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hb := mass_transfer_of_eval
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := p) (q := Function.update q v k) (n := N) (m := M + 1))
    (fun A => rightRepresentation A v k hq)
    (rightObservation p q N M v k) (rightSource p q N M v k hq)
    (rightObservation_separates p q N M v k) (right_atom_eval v k hq)
    ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
    (fun A => rightRepresentation_mass_le A v k hq) B T h
  exact hb

/-- The actual output and its mass bound are DERIVED, never supplied as
raw-transfer assumptions or existence structure fields. -/
theorem openingLeft_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (Function.update p v k) q (N + 1) M,
      (∀ uw, leftObservation p q N M v k uw T.val = leftSource p q N M v k hp uw B.val) ∧
      atomicMass T ≤ ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  have he := exists_transfer_of_atoms
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := Function.update p v k) (q := q) (n := N + 1) (m := M))
    (fun A => leftRepresentation A v k hp)
    (leftObservation p q N M v k) (leftSource p q N M v k hp)
    (leftObservation_separates p q N M v k) (left_atom_eval v k hp)
    ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
    (fun A => leftRepresentation_mass_le A v k hp) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (Function.update p v k) q (N + 1) M := ⟨T.val, T.property⟩
  exact ⟨T', hT, openingLeft_mass_le v k hp B T' hT⟩

theorem openingRight_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan p (Function.update q v k) N (M + 1),
      (∀ uw, rightObservation p q N M v k uw T.val = rightSource p q N M v k hq uw B.val) ∧
      atomicMass T ≤ ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  have he := exists_transfer_of_atoms
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := p) (q := Function.update q v k) (n := N) (m := M + 1))
    (fun A => rightRepresentation A v k hq)
    (rightObservation p q N M v k) (rightSource p q N M v k hq)
    (rightObservation_separates p q N M v k) (right_atom_eval v k hq)
    ((edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
    (fun A => rightRepresentation_mass_le A v k hq) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan p (Function.update q v k) N (M + 1) := ⟨T.val, T.property⟩
  exact ⟨T', hT, openingRight_mass_le v k hq B T' hT⟩

theorem openingLeft_two_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (B : diagramSpan p q N M)
    (hbudget : edgeBudget p q N M ≤ 2) :
    ∃ T : diagramSpan (Function.update p v k) q (N + 1) M,
      (∀ uw, leftObservation p q N M v k uw T.val = leftSource p q N M v k hp uw B.val) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  obtain ⟨T, hT, hb⟩ := openingLeft_exists v k hp B
  refine ⟨T, hT, hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right ?_ (atomicMass_nonneg B)
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbudget) (by positivity)

theorem openingRight_two_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (B : diagramSpan p q N M)
    (hbudget : edgeBudget p q N M ≤ 2) :
    ∃ T : diagramSpan p (Function.update q v k) N (M + 1),
      (∀ uw, rightObservation p q N M v k uw T.val = rightSource p q N M v k hq uw B.val) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B := by
  obtain ⟨T, hT, hb⟩ := openingRight_exists v k hq B
  refine ⟨T, hT, hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right ?_ (atomicMass_nonneg B)
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbudget) (by positivity)

theorem inverse_degree_bound (t k : ℕ) (ht : 0 < t) (hp : t ≤ k + 1) :
    (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 4 / ((t + 1 : ℕ) : ℝ) := by
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
    (by positivity : (0 : ℝ) < ((t + 1 : ℕ) : ℝ))).mpr
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpr : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hp
  push_cast at hpr ⊢
  nlinarith

/-- Exactly the original Q valence equation and the A/B or C stripped
output valence imply the edge budget; no new cap on atoms is assumed. -/
theorem edgeBudget_le_two_of_original_valence {a : ℕ} (p q : Fin a → ℕ)
    (N M r ell : ℕ)
    (hval : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) + 4 * ell = 2 * r + 6)
    (hout : N + M = 2 * r + 4 ∨ N + M = 2 * r + 2) : edgeBudget p q N M ≤ 2 := by
  unfold edgeBudget
  rcases hout with hAB | hC <;> omega

theorem openingLeft_original_valence_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (B : diagramSpan p q N M) (r ell : ℕ)
    (hval : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) + 4 * ell = 2 * r + 6)
    (hout : N + M = 2 * r + 4 ∨ N + M = 2 * r + 2) :
    ∃ T : diagramSpan (Function.update p v k) q (N + 1) M,
      (∀ uw, leftObservation p q N M v k uw T.val = leftSource p q N M v k hp uw B.val) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B :=
  openingLeft_two_exists v k hp B (edgeBudget_le_two_of_original_valence p q N M r ell hval hout)

theorem openingRight_original_valence_exists {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (B : diagramSpan p q N M) (r ell : ℕ)
    (hval : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) + 4 * ell = 2 * r + 6)
    (hout : N + M = 2 * r + 4 ∨ N + M = 2 * r + 2) :
    ∃ T : diagramSpan p (Function.update q v k) N (M + 1),
      (∀ uw, rightObservation p q N M v k uw T.val = rightSource p q N M v k hq uw B.val) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B :=
  openingRight_two_exists v k hq B (edgeBudget_le_two_of_original_valence p q N M r ell hval hout)

end ProjectiveTwistorEinsteinGerms.AtomicOpeningMass
end
