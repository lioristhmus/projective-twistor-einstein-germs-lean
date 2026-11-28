module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalLowerPairRepresentation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLowerSubstitutionMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms
open BiTensorDiagonal TensorAverageAdjoint BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open DiagramBlockEmbedding AtomicFreeFactorExtension SpecifiedRawLowerInputs OuterPairRepresentationCore
open ActualFirstOpening ActualPrimedReplacement OriginalLowerPairRepresentation ActualChosenFactorTransfer

variable {a b : ℕ} {P Q : Fin (a + 1) → ℕ} {p q : Fin b → ℕ} {k n m : ℕ}

def lowerLeftLinear (n m : ℕ) (c : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ (n + 1) m where
  toFun U := TensorLowerNorm.lower n m U c
  map_add' U V := by
    apply joint_diagonal_injective (n + 1) m
    simp only [joint_add, TensorLowerNorm.joint_lower]
    by_cases hc : c = 0
    · simp only [ite_eq_left hc]
      ring
    · simp only [ite_eq_right hc]
      ring
  map_smul' z U := by
    apply joint_diagonal_injective (n + 1) m
    simp only [joint_smul, TensorLowerNorm.joint_lower, RingHom.id_apply]
    by_cases hc : c = 0
    · simp only [ite_eq_left hc, mul_smul_comm, smul_neg]
    · simp only [ite_eq_right hc, mul_smul_comm]

def lowerRightLinear (n m : ℕ) (c : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n (m + 1) where
  toFun U := TensorRightLowerNorm.rightLower n m U c
  map_add' U V := by
    apply joint_diagonal_injective n (m + 1)
    simp only [joint_add, TensorRightLowerNorm.joint_rightLower]
    by_cases hc : c = 0
    · simp only [ite_eq_left hc]
      ring
    · simp only [ite_eq_right hc]
      ring
  map_smul' z U := by
    apply joint_diagonal_injective n (m + 1)
    simp only [joint_smul, TensorRightLowerNorm.joint_rightLower, RingHom.id_apply]
    by_cases hc : c = 0
    · simp only [ite_eq_left hc, mul_smul_comm, smul_neg]
    · simp only [ite_eq_right hc, mul_smul_comm]

def rawLeftBilinear (v : Fin (a + 1)) (hp : P v = k + 1)
    (U : Inputs (Function.update P v k) Q v p q) :
    CoefficientMap P Q (n + 1) m →ₗ[ℂ] CoefficientMap p q k (Q v) →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B := LinearMap.pi (fun c => (jointLinear (n + 1) m).comp
    ((B.toLinearMap (baseFamily P Q v (leftExternal P Q v k p q U)) v).comp
      ((castLinear hp.symm rfl).comp ((lowerLeftLinear k (Q v) c).comp
        (ActualCoefficientSubstitution.inputEval p q k (Q v) (innerInputs _ _ p q U))))))
  map_add' B D := by
    apply LinearMap.ext
    intro C
    funext c
    exact (jointLinear (n + 1) m).map_add _ _
  map_smul' z B := by
    apply LinearMap.ext
    intro C
    funext c
    exact (jointLinear (n + 1) m).map_smul z _

def rawRightBilinear (v : Fin (a + 1)) (hq : Q v = k + 1)
    (U : Inputs P (Function.update Q v k) v p q) :
    CoefficientMap P Q n (m + 1) →ₗ[ℂ] CoefficientMap p q (P v) k →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B := LinearMap.pi (fun c => (jointLinear n (m + 1)).comp
    ((B.toLinearMap (baseFamily P Q v (rightExternal P Q v k p q U)) v).comp
      ((castLinear rfl hq.symm).comp ((lowerRightLinear (P v) k c).comp
        (ActualCoefficientSubstitution.inputEval p q (P v) k (innerInputs _ _ p q U))))))
  map_add' B D := by
    apply LinearMap.ext
    intro C
    funext c
    exact (jointLinear n (m + 1)).map_add _ _
  map_smul' z B := by
    apply LinearMap.ext
    intro C
    funext c
    exact (jointLinear n (m + 1)).map_smul z _

/-- Actual original raw-lower inner substitution followed by the exact
chosen-spin transferred lower coefficient. Linear in BOTH actual coefficient maps. -/
def leftSource (v : Fin (a + 1)) (hp : P v = k + 1)
    (U : Inputs (Function.update P v k) Q v p q) :
    CoefficientMap P Q (n + 1) m →ₗ[ℂ] CoefficientMap p q k (Q v) →ₗ[ℂ] BiPoly where
  toFun B := ((-((n + 1 : ℕ) : ℂ)⁻¹) • stripLeft (n + 1)).comp (rawLeftBilinear v hp U B)
  map_add' B D := by
    apply LinearMap.ext
    intro C
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' z B := by
    apply LinearMap.ext
    intro C
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

def rightSource (v : Fin (a + 1)) (hq : Q v = k + 1)
    (U : Inputs P (Function.update Q v k) v p q) :
    CoefficientMap P Q n (m + 1) →ₗ[ℂ] CoefficientMap p q (P v) k →ₗ[ℂ] BiPoly where
  toFun B := ((-((m + 1 : ℕ) : ℂ)⁻¹) • stripRight (m + 1)).comp (rawRightBilinear v hq U B)
  map_add' B D := by
    apply LinearMap.ext
    intro C
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' z B := by
    apply LinearMap.ext
    intro C
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem leftSource_raw (v : Fin (a + 1)) (hp : P v = k + 1)
    (U : Inputs (Function.update P v k) Q v p q)
    (B : CoefficientMap P Q (n + 1) m) (C : CoefficientMap p q k (Q v)) :
    leftSource v hp U B C = -((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1)
      (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp B C U) := by
  change -((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1)
      (fun c => jointLinear (n + 1) m (B (Function.update
        (baseFamily P Q v (leftExternal P Q v k p q U)) v
        (castLinear hp.symm rfl (lowerLeftLinear k (Q v) c (C (innerInputs _ _ p q U))))))) = _
  apply congrArg (fun D => -((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1) D)
  funext c
  rw [jointLinear_apply, castLinear_apply]
  change jointDiagonal (n + 1) m (B (lowerReplacement P Q
    (baseFamily P Q v (leftExternal P Q v k p q U)) v k hp (C (innerInputs _ _ p q U)) c)) = _
  rw [lower_left_insert]
  rfl

private theorem rightSource_raw (v : Fin (a + 1)) (hq : Q v = k + 1)
    (U : Inputs P (Function.update Q v k) v p q)
    (B : CoefficientMap P Q n (m + 1)) (C : CoefficientMap p q (P v) k) :
    rightSource v hq U B C = -((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1)
      (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq B C U) := by
  change -((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1)
      (fun c => jointLinear n (m + 1) (B (Function.update
        (baseFamily P Q v (rightExternal P Q v k p q U)) v
        (castLinear rfl hq.symm (lowerRightLinear (P v) k c (C (innerInputs _ _ p q U))))))) = _
  apply congrArg (fun D => -((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1) D)
  funext c
  rw [jointLinear_apply, castLinear_apply]
  change jointDiagonal n (m + 1) (B (lowerReplacementRight P Q
    (baseFamily P Q v (rightExternal P Q v k p q U)) v k hq (C (innerInputs _ _ p q U)) c)) = _
  rw [lower_right_insert]
  rfl

theorem leftSource_apply (v : Fin (a + 1)) (hp : P v = k + 1)
    (U : Inputs (Function.update P v k) Q v p q)
    (B : CoefficientMap P Q (n + 1) m) (C : CoefficientMap p q k (Q v)) :
    leftSource v hp U B C = stripLeft (n + 1)
      (fun c => jointDiagonal (n + 1) m (transferTensorLeft n m
        (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp B C U) c)) := by
  rw [leftSource_raw]
  simp_rw [transferTensorLeft_joint]
  exact (stripLeft_transfer (n + 1)
    (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp B C U) (by omega)).symm

theorem rightSource_apply (v : Fin (a + 1)) (hq : Q v = k + 1)
    (U : Inputs P (Function.update Q v k) v p q)
    (B : CoefficientMap P Q n (m + 1)) (C : CoefficientMap p q (P v) k) :
    rightSource v hq U B C = stripRight (m + 1)
      (fun c => jointDiagonal n (m + 1) (transferTensorRight n m
        (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq B C U) c)) := by
  rw [rightSource_raw]
  simp_rw [transferTensorRight_joint]
  exact (stripRight_transfer (m + 1)
    (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq B C U) (by omega)).symm

def leftRepresentation (v : Fin (a + 1)) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (A : Atom P Q (n + 1) m) (C : Atom p q k (Q v)) :
    Atom (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m →₀ ℂ :=
  Classical.choose (left_all A v hp C hbudget)

def rightRepresentation (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (A : Atom P Q n (m + 1)) (C : Atom p q (P v) k) :
    Atom (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m →₀ ℂ :=
  Classical.choose (right_all A v hq C hbudget)

theorem leftRepresentation_mass_le (v : Fin (a + 1)) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (A : Atom P Q (n + 1) m) (C : Atom p q k (Q v)) :
    FiniteAtomicMass.coefficientMass (leftRepresentation v hp hbudget A C) ≤ 2 / ((n + 1 : ℕ) : ℝ) :=
  (Classical.choose_spec (left_all A v hp C hbudget)).1

theorem rightRepresentation_mass_le (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (A : Atom P Q n (m + 1)) (C : Atom p q (P v) k) :
    FiniteAtomicMass.coefficientMass (rightRepresentation v hq hbudget A C) ≤ 2 / ((m + 1 : ℕ) : ℝ) :=
  (Classical.choose_spec (right_all A v hq C hbudget)).1

theorem leftRepresentation_eval (v : Fin (a + 1)) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (A : Atom P Q (n + 1) m) (C : Atom p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) :
    AtomicCrossEdgeMass.observation _ _ p q n m U
        (FiniteAtomicMass.synthesis atomMap (leftRepresentation v hp hbudget A C)) =
      leftSource v hp U (atomMap A) (atomMap C) := by
  rw [leftSource_apply]
  exact (Classical.choose_spec (left_all A v hp C hbudget)).2 U

theorem rightRepresentation_eval (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (A : Atom P Q n (m + 1)) (C : Atom p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) :
    AtomicCrossEdgeMass.observation _ _ p q n m U
        (FiniteAtomicMass.synthesis atomMap (rightRepresentation v hq hbudget A C)) =
      rightSource v hq U (atomMap A) (atomMap C) := by
  rw [rightSource_apply]
  exact (Classical.choose_spec (right_all A v hq C hbudget)).2 U

/-- BOTH defining infima of the ORIGINAL coefficient spaces. Target
existence, exact all-input readout and mass are all derived from the proved
finite representations for EVERY actual outer/inner atom pair. -/
theorem left_exists (v : Fin (a + 1)) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v)) :
    ∃ T : diagramSpan (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs (Function.update P v k) Q v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U T.val =
          stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (transferTensorLeft n m
            (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U) c))) ∧
      atomicMass T ≤ (2 / ((n + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨T, hT, hm⟩ := AtomicBilinearTransport.exists_bilinear_transfer
    (atomMap (p := P) (q := Q) (n := n + 1) (m := m))
    (atomMap (p := p) (q := q) (n := k) (m := Q v))
    (atomMap (p := degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (q := degrees (fun i => Q (v.succAbove i)) q) (n := n) (m := m))
    (leftRepresentation v hp hbudget) (AtomicCrossEdgeMass.observation _ _ p q n m)
    (leftSource v hp) (AtomicCrossEdgeMass.observation_separates _ _ p q n m)
    (fun U A D => leftRepresentation_eval v hp hbudget A D U)
    (2 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    (leftRepresentation_mass_le v hp hbudget) B C
  refine ⟨T, ?_, ?_⟩
  · intro U
    simpa only [leftSource_apply] using hT U
  · simpa only [atomicMass] using hm

theorem right_exists (v : Fin (a + 1)) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m,
      (∀ U : Inputs P (Function.update Q v k) v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U T.val =
          stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (transferTensorRight n m
            (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U) c))) ∧
      atomicMass T ≤ (2 / ((m + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨T, hT, hm⟩ := AtomicBilinearTransport.exists_bilinear_transfer
    (atomMap (p := P) (q := Q) (n := n) (m := m + 1))
    (atomMap (p := p) (q := q) (n := P v) (m := k))
    (atomMap (p := degrees (fun i => P (v.succAbove i)) p)
      (q := degrees (fun i => Function.update Q v k (v.succAbove i)) q) (n := n) (m := m))
    (rightRepresentation v hq hbudget) (AtomicCrossEdgeMass.observation _ _ p q n m)
    (rightSource v hq) (AtomicCrossEdgeMass.observation_separates _ _ p q n m)
    (fun U A D => rightRepresentation_eval v hq hbudget A D U)
    (2 / ((m + 1 : ℕ) : ℝ)) (by positivity)
    (rightRepresentation_mass_le v hq hbudget) B C
  refine ⟨T, ?_, ?_⟩
  · intro U
    simpa only [rightSource_apply] using hT U
  · simpa only [atomicMass] using hm

end ProjectiveTwistorEinsteinGerms.OriginalLowerSubstitutionMass
end
