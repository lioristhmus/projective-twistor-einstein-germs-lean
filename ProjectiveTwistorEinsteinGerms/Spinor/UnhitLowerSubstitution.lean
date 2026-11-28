module

public import ProjectiveTwistorEinsteinGerms.Spinor.UnhitLowerDiagram
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualRawLowerComposition
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualChosenLowerTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UnhitLowerSubstitution

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous BiOpeningAlgebra BiSpinSwap
open BiOutputTransfer ActualSecondOpening ActualChosenFactorTransfer
open NormalizedContractionDiagram DiagramBlockEmbedding OuterPairRepresentationCore
open AtomicFreeFactorExtension SpecifiedRawLowerInputs UnhitLowerDiagram
open scoped BigOperators

variable {a b : ℕ} {P Q : Fin (a + 1) → ℕ} {p q : Fin b → ℕ} {k n m : ℕ}

def leftBase (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) : MixedInput ℂ n m :=
  atomMap (lowerLeftAtom A v k hp hv)
    (insertFamily (Function.update P v k) Q v k (Q v) (Function.update_self v k P) rfl
      (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))

def rightBase (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) : MixedInput ℂ n m :=
  atomMap (lowerRightAtom A v k hq hv)
    (insertFamily P (Function.update Q v k) v (P v) k rfl (Function.update_self v k Q)
      (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))

theorem leftBase_joint (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) :
    jointDiagonal n m (leftBase A v hp hv C U) =
      ActualCoefficientSubstitution.source (Function.update P v k) Q v p q k (Q v) n m
        (Function.update_self v k P) rfl U (atomMap (lowerLeftAtom A v k hp hv)) C := by
  exact (ActualCoefficientSubstitution.source_apply (Function.update P v k) Q v p q
    k (Q v) n m (Function.update_self v k P) rfl U (atomMap (lowerLeftAtom A v k hp hv)) C).symm

theorem rightBase_joint (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) :
    jointDiagonal n m (rightBase A v hq hv C U) =
      ActualCoefficientSubstitution.source P (Function.update Q v k) v p q (P v) k n m
        rfl (Function.update_self v k Q) U (atomMap (lowerRightAtom A v k hq hv)) C := by
  exact (ActualCoefficientSubstitution.source_apply P (Function.update Q v k) v p q
    (P v) k n m rfl (Function.update_self v k Q) U (atomMap (lowerRightAtom A v k hq hv)) C).symm

theorem left_raw_source (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) (c : SpinIndex) :
    ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) C U c =
      lowerLeft (jointDiagonal n m (leftBase A v hp hv C U)) c := by
  have h := left_actual A v k hp hv (baseFamily P Q v (leftExternal P Q v k p q U))
    (C (innerInputs _ _ p q U)) c
  rw [lower_left_insert, left_replace_insert] at h
  exact h

theorem right_raw_source (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) (c : SpinIndex) :
    ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) C U c =
      lowerRight (jointDiagonal n m (rightBase A v hq hv C U)) c := by
  have h := right_actual A v k hq hv (baseFamily P Q v (rightExternal P Q v k p q U))
    (C (innerInputs _ _ p q U)) c
  rw [lower_right_insert, right_replace_insert] at h
  exact h

private theorem lower_coeff (H : BiPoly) (c : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (lowerLeft H c).coeff d = NormalizedFreeIndexPolynomial.lower (H.coeff d) c := by
  fin_cases c
  · change (-(C (X 1) * H)).coeff d = -(X 1 * H.coeff d)
    have h (J : BiPoly) : (-J).coeff d = -(J.coeff d) := by
      simpa only [MvPolynomial.lcoeff_apply] using
        (MvPolynomial.lcoeff NormalizedFreeIndexPolynomial.Poly d).map_neg J
    rw [h, coeff_C_mul]
  · change (C (X 0) * H).coeff d = X 0 * H.coeff d
    rw [coeff_C_mul]

theorem strip_left_lower (n m : ℕ) (S : MixedInput ℂ n m) :
    stripLeft (n + 1) (fun c => lowerLeft (jointDiagonal n m S) c) = jointDiagonal n m S := by
  apply MvPolynomial.ext
  intro d
  rw [stripLeft_coeff]
  simp only [lower_coeff]
  exact strip_lower n _ (BiTensorHomogeneous.joint_coeff_homogeneous n m S d)

theorem strip_right_lower (n m : ℕ) (S : MixedInput ℂ n m) :
    stripRight (m + 1) (fun c => lowerRight (jointDiagonal n m S) c) = jointDiagonal n m S := by
  have h := strip_left_lower m n (TensorRightLowerNorm.swap n m S)
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_stripLeft, flip_lowerLeft, flip_involutive] using hf

theorem left_strip_source (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) :
    stripLeft (n + 1) (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp
      (atomMap A) C U) = jointDiagonal n m (leftBase A v hp hv C U) := by
  have h : ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) C U =
      fun c => lowerLeft (jointDiagonal n m (leftBase A v hp hv C U)) c := by
    funext c
    exact left_raw_source A v hp hv C U c
  rw [h]
  exact strip_left_lower n m _

theorem right_strip_source (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) :
    stripRight (m + 1) (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq
      (atomMap A) C U) = jointDiagonal n m (rightBase A v hq hv C U) := by
  have h : ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) C U =
      fun c => lowerRight (jointDiagonal n m (rightBase A v hq hv C U)) c := by
    funext c
    exact right_raw_source A v hq hv C U c
  rw [h]
  exact strip_right_lower n m _

theorem left_exists (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (hbudget : edgeBudget P Q (n + 1) m ≤ 1)
    (C : Atom p q k (Q v)) :
    ∃ R : Atom (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 ∧ ∀ U : Inputs (Function.update P v k) Q v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
          stripLeft (n + 1) (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp
            (atomMap A) (atomMap C) U) := by
  have hA : A.leftEdges + A.rightEdges ≤ 1 := by rw [total_edges_eq A]; exact hbudget
  have hB : edgeBudget (Function.update P v k) Q n m ≤ 1 := by
    change ((∑ i, Function.update P v k i) + (∑ i, Q i) - (n + m)) / 2 ≤ 1
    rw [← total_edges_eq (lowerLeftAtom A v k hp hv)]
    exact hA
  obtain ⟨R, hR, hE⟩ := OneEdgePairRepresentation.all_pairs (Function.update P v k) Q v p q
    k (Q v) n m (Function.update_self v k P) rfl hB (lowerLeftAtom A v k hp hv) C
  refine ⟨R, hR, ?_⟩
  intro U
  exact (hE U).trans ((leftBase_joint A v hp hv (atomMap C) U).symm.trans
    (left_strip_source A v hp hv (atomMap C) U).symm)

theorem right_exists (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (hbudget : edgeBudget P Q n (m + 1) ≤ 1)
    (C : Atom p q (P v) k) :
    ∃ R : Atom (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 ∧ ∀ U : Inputs P (Function.update Q v k) v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
          stripRight (m + 1) (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq
            (atomMap A) (atomMap C) U) := by
  have hA : A.leftEdges + A.rightEdges ≤ 1 := by rw [total_edges_eq A]; exact hbudget
  have hB : edgeBudget P (Function.update Q v k) n m ≤ 1 := by
    change ((∑ i, P i) + (∑ i, Function.update Q v k i) - (n + m)) / 2 ≤ 1
    rw [← total_edges_eq (lowerRightAtom A v k hq hv)]
    exact hA
  obtain ⟨R, hR, hE⟩ := OneEdgePairRepresentation.all_pairs P (Function.update Q v k) v p q
    (P v) k n m rfl (Function.update_self v k Q) hB (lowerRightAtom A v k hq hv) C
  refine ⟨R, hR, ?_⟩
  intro U
  exact (hE U).trans ((rightBase_joint A v hq hv (atomMap C) U).symm.trans
    (right_strip_source A v hq hv (atomMap C) U).symm)

theorem left_transferred_exists (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (hv : incidentPorts A.left v = []) (hbudget : edgeBudget P Q (n + 1) m ≤ 1)
    (C : Atom p q k (Q v)) :
    ∃ R : Atom (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
        ∀ U : Inputs (Function.update P v k) Q v p q,
          AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (transferTensorLeft n m
              (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp
                (atomMap A) (atomMap C) U) c)) := by
  obtain ⟨R, hR, hE⟩ := left_exists A v hp hv hbudget C
  refine ⟨(-((n + 1 : ℕ) : ℂ)⁻¹) • R, ?_, ?_⟩
  · rw [FiniteAtomicMass.coefficientMass_smul]
    calc
      _ ≤ ‖-((n + 1 : ℕ) : ℂ)⁻¹‖ * 1 := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = _ := by simp only [mul_one, norm_neg, norm_inv, Complex.norm_natCast, one_div]
  · intro U
    rw [map_smul, map_smul, hE U]
    simp_rw [transferTensorLeft_joint]
    exact (stripLeft_transfer (n + 1)
      (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) (atomMap C) U)
      (by omega)).symm

theorem right_transferred_exists (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hv : incidentPorts A.right v = []) (hbudget : edgeBudget P Q n (m + 1) ≤ 1)
    (C : Atom p q (P v) k) :
    ∃ R : Atom (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 / ((m + 1 : ℕ) : ℝ) ∧
        ∀ U : Inputs P (Function.update Q v k) v p q,
          AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (transferTensorRight n m
              (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq
                (atomMap A) (atomMap C) U) c)) := by
  obtain ⟨R, hR, hE⟩ := right_exists A v hq hv hbudget C
  refine ⟨(-((m + 1 : ℕ) : ℂ)⁻¹) • R, ?_, ?_⟩
  · rw [FiniteAtomicMass.coefficientMass_smul]
    calc
      _ ≤ ‖-((m + 1 : ℕ) : ℂ)⁻¹‖ * 1 := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = _ := by simp only [mul_one, norm_neg, norm_inv, Complex.norm_natCast, one_div]
  · intro U
    rw [map_smul, map_smul, hE U]
    simp_rw [transferTensorRight_joint]
    exact (stripRight_transfer (m + 1)
      (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) (atomMap C) U)
      (by omega)).symm

end ProjectiveTwistorEinsteinGerms.UnhitLowerSubstitution
end
