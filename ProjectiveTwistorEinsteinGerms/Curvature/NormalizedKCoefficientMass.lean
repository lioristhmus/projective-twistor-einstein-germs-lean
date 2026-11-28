module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKTypedInputs
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualJstarPolynomial
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerFullCoefficients
public import ProjectiveTwistorEinsteinGerms.Curvature.MInputABCImageAction
public import ProjectiveTwistorEinsteinGerms.Spinor.FullCurvatureABCSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKCoefficientMass

open FixedTangent Spinor HighestCurvature FiniteCurvature BiTensorDiagonal
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open ActualSpencerSpectralComponents OriginalUpperRowsTensorBridge
open ActualABCAssembly ABCAtomicMass ABCRawRestoration FullTensorHermitianNorm
open AveragedTensorDiagonal FullCurvatureInput FullCurvatureABCSource
open NormalizedKMixedInputs
open scoped BigOperators

/-- The SAME original three finite ABC families with the ACTUAL M scale. -/
def positiveABC (n m : ℕ) : Blocks ![4, n] ![0, m] n m :=
  ABCSpencerMass.scale (WeylABCFamily.plus n m)

def negativeABC (n m : ℕ) : Blocks ![0, n] ![4, m] n m :=
  ABCSpencerMass.scale (WeylABCFamily.minus n m)

def scalarABC (n m : ℕ) : Blocks ![0, n] ![0, m] n m :=
  ABCSpencerMass.scale (ScalarLambdaABCMass.curvature_payload n m)

/-- A finite sum of the original weighted infimum masses on distinct
ordered input types. This introduces no replacement tensor norm. -/
def coefficientMass (n m : ℕ) : ℝ :=
  mass (positiveABC n m) + mass (negativeABC n m) + mass (scalarABC n m)

def coefficientSource (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0)
    (Λ : ℂ) (T : MixedInput ℂ n m) : Index → MixedInput ℂ (n + 1) (m + 1) :=
  assemble (positiveABC n m) (WeylResidualTensor.inputs 4 0 n m V T) +
    assemble (negativeABC n m) (WeylResidualTensor.inputs 0 4 n m W T) +
    assemble (scalarABC n m) (ScalarTwoInputAtom.inputs n m Λ T)

private theorem projector_add (n m : ℕ) (l r : Bool) (D E : Index → MixedInput ℂ n m) :
    projectComponent n m l r (D + E) = projectComponent n m l r D + projectComponent n m l r E := by
  apply originalArray_injective n m
  rw [originalArray_projectComponent, originalArray_add, map_add,
    originalArray_add, originalArray_projectComponent, originalArray_projectComponent]

private theorem MInput_add (n m : ℕ) (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MInput n m (D + E) = MInput n m D + MInput n m E := by
  unfold MInput
  rw [projector_add, projector_add, projector_add]
  simp only [smul_add]
  module

private theorem MInput_assemble_scale {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    MInput n m (assemble B U) = assemble (ABCSpencerMass.scale B) U := by
  exact (MInputABCImageAction.MInput_ABC_scaling n m
    (B.1.val U) (B.2.1.val U) (B.2.2.val U)).trans (ABCSpencerMass.assemble_scale B U).symm

/-- Actual typed full-curvature source, without the original-Q/Hermitian wrappers. -/
theorem actual_full_source (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0)
    (Λ : ℂ) (T : MixedInput ℂ n m) :
    MInput n m (JAdjointInput n m
      (tau n m (doubleReadout n m (fullK n m V W Λ T)))) =
        coefficientSource n m V W Λ T := by
  have hJ : JAdjointInput n m (tau n m (doubleReadout n m (fullK n m V W Λ T))) =
      fullInput n m V W Λ T := by
    rw [ActualJstarPolynomial.tau_doubleReadout, ActualJstarPolynomial.JAdjoint_double_average]
    rfl
  rw [hJ, ← source_eq_fullInput]
  simp only [source, MInput_add, MInput_assemble_scale,
    coefficientSource, positiveABC, negativeABC, scalarABC]
  rfl

/-- The full-tensor norm and its injective readout imply genuine zero
when a coefficient is evaluated at a zero occurrence input. -/
private theorem assemble_input_zero {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m)
    (hv : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (i : Fin a) (hi : U i = 0) :
    assemble B U = 0 := by
  have hP : (∏ j : Fin a, fullNorm (p j) (q j) (U j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (fullNorm_eq_zero_iff (p i) (q i) (U i)).mpr hi
  have hn := norm_assemble_le_four_mass B hv U
  rw [hP, mul_zero] at hn
  have he : outerTensor (n + 1) (m + 1) (assemble B U) = 0 :=
    norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have hz : outerTensor (n + 1) (m + 1)
      (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    simpa only [zero_smul] using outerTensor_smul (n + 1) (m + 1)
      (0 : ℂ) (0 : Index → MixedInput ℂ (n + 1) (m + 1))
  exact outerTensor_injective (n + 1) (m + 1) (he.trans hz.symm)

private theorem assemble_Weyl_zero (N M n m : ℕ) (hNM : N + M ≤ 4)
    (B : Blocks ![N, n] ![M, m] n m) (T : MixedInput ℂ n m) :
    assemble B (WeylResidualTensor.inputs N M n m 0 T) = 0 := by
  apply assemble_input_zero B ?_ _ 0 rfl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private theorem scalarInput_zero : ScalarTwoInputAtom.scalarInput 0 = 0 := by
  apply (fullNorm_eq_zero_iff 0 0 _).mp
  rw [ScalarTwoInputAtom.scalarInput_fullNorm, norm_zero]

private theorem assemble_scalar_zero (n m : ℕ)
    (B : Blocks ![0, n] ![0, m] n m) (T : MixedInput ℂ n m) :
    assemble B (ScalarTwoInputAtom.inputs n m 0 T) = 0 := by
  apply assemble_input_zero B ?_ _ 0 scalarInput_zero
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private theorem source_positive (n m : ℕ) (X : FreePlus ℂ 0) (T : MixedInput ℂ n m) :
    coefficientSource n m X 0 0 T =
      assemble (positiveABC n m) (WeylResidualTensor.inputs 4 0 n m X T) := by
  unfold coefficientSource
  rw [assemble_Weyl_zero 0 4 n m (by decide) (negativeABC n m) T,
    assemble_scalar_zero n m (scalarABC n m) T]
  simp only [add_zero]

private theorem source_negative (n m : ℕ) (X : FreeMinus ℂ 0) (T : MixedInput ℂ n m) :
    coefficientSource n m 0 X 0 T =
      assemble (negativeABC n m) (WeylResidualTensor.inputs 0 4 n m X T) := by
  unfold coefficientSource
  rw [assemble_Weyl_zero 4 0 n m (by decide) (positiveABC n m) T,
    assemble_scalar_zero n m (scalarABC n m) T]
  simp only [zero_add, add_zero]

private theorem source_scalar (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    coefficientSource n m 0 0 Λ T =
      assemble (scalarABC n m) (ScalarTwoInputAtom.inputs n m Λ T) := by
  unfold coefficientSource
  rw [assemble_Weyl_zero 4 0 n m (by decide) (positiveABC n m) T,
    assemble_Weyl_zero 0 4 n m (by decide) (negativeABC n m) T]
  simp only [zero_add]

/-- Recover ANY original full zero-spin input from its literal scalar component. -/
theorem scalarInput_read (X : MixedInput ℂ 0 0) :
    ScalarTwoInputAtom.scalarInput (mixedComponent ℂ 0 0 0 0 X) = X := by
  apply mixedComponent_ext ℂ
  intro i j
  have hi : i = 0 := by
    apply Fin.ext
    have h := i.isLt
    omega
  have hj : j = 0 := by
    apply Fin.ext
    have h := j.isLt
    omega
  subst i
  subst j
  rw [ScalarTwoInputAtom.scalarInput, averagedTensor, mixedComponent_inverse]
  simp [NestedFreeProjection.average]

private theorem scalar_inputs_read (n m : ℕ) (X : MixedInput ℂ 0 0)
    (T : MixedInput ℂ n m) :
    ScalarTwoInputAtom.inputs n m (mixedComponent ℂ 0 0 0 0 X) T =
      WeylResidualTensor.inputs 0 0 n m X T := by
  funext i
  fin_cases i
  · exact scalarInput_read X
  · rfl

private theorem positive_action_source (V : CurvatureInput) (r : ℕ) (W : TargetInput r) :
    MInput (r + 4) r (JAdjointInput (r + 4) r
      (tau (r + 4) r (doubleReadout (r + 4) r
        (NormalizedKIndependentAction.plusCoefficient V r W)))) =
      coefficientSource (r + 4) r V.1.1 V.1.2 V.2 W.1 := by
  have he : NormalizedKIndependentAction.plusCoefficient V r W =
      fullK (r + 4) r V.1.1 V.1.2 V.2 W.1 := by
    funext a b
    apply joint_diagonal_injective (r + 4) r
    rw [NormalizedKIndependentAction.joint_plusCoefficient_epsilon, joint_fullK]
  rw [he, actual_full_source]

private theorem negative_action_source (V : CurvatureInput) (r : ℕ) (W : TargetInput r) :
    MInput r (r + 4) (JAdjointInput r (r + 4)
      (tau r (r + 4) (doubleReadout r (r + 4)
        (NormalizedKIndependentAction.minusCoefficient V r W)))) =
      coefficientSource r (r + 4) V.1.1 V.1.2 V.2 W.2 := by
  have he : NormalizedKIndependentAction.minusCoefficient V r W =
      fullK r (r + 4) V.1.1 V.1.2 V.2 W.2 := by
    funext a b
    apply joint_diagonal_injective r (r + 4)
    rw [NormalizedKIndependentAction.joint_minusCoefficient_epsilon, joint_fullK]
  rw [he, actual_full_source]

/-- All six EXACT ordered full coefficients, with coefficient one and no
ABC/source premise. The two original input positions stay independent. -/
theorem positive_positive_source (r : ℕ) (X : FreePlus ℂ 0) (T : FreePlus ℂ r) :
    MInput (r + 4) r (JAdjointInput (r + 4) r
      (tau (r + 4) r (doubleReadout (r + 4) r
        (NormalizedKTypedInputs.positiveCoefficient
          (NormalizedKTypedInputs.positiveVariable 0) r X T)))) =
      assemble (positiveABC (r + 4) r) (WeylResidualTensor.inputs 4 0 (r + 4) r X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.positive_positive r X T a b))
  rw [he, positive_action_source, source_positive]

theorem positive_negative_source (r : ℕ) (X : FreeMinus ℂ 0) (T : FreePlus ℂ r) :
    MInput (r + 4) r (JAdjointInput (r + 4) r
      (tau (r + 4) r (doubleReadout (r + 4) r
        (NormalizedKTypedInputs.positiveCoefficient
          (NormalizedKTypedInputs.negativeVariable 0) r X T)))) =
      assemble (negativeABC (r + 4) r) (WeylResidualTensor.inputs 0 4 (r + 4) r X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.positive_negative r X T a b))
  rw [he, positive_action_source, source_negative]

theorem positive_scalar_source (r : ℕ) (X : MixedInput ℂ 0 0) (T : FreePlus ℂ r) :
    MInput (r + 4) r (JAdjointInput (r + 4) r
      (tau (r + 4) r (doubleReadout (r + 4) r
        (NormalizedKTypedInputs.positiveCoefficient (.inl ()) r X T)))) =
      assemble (scalarABC (r + 4) r) (WeylResidualTensor.inputs 0 0 (r + 4) r X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.positive_scalar r X T a b))
  rw [he, positive_action_source, source_scalar, scalar_inputs_read]

theorem negative_positive_source (r : ℕ) (X : FreePlus ℂ 0) (T : FreeMinus ℂ r) :
    MInput r (r + 4) (JAdjointInput r (r + 4)
      (tau r (r + 4) (doubleReadout r (r + 4)
        (NormalizedKTypedInputs.negativeCoefficient
          (NormalizedKTypedInputs.positiveVariable 0) r X T)))) =
      assemble (positiveABC r (r + 4)) (WeylResidualTensor.inputs 4 0 r (r + 4) X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.negative_positive r X T a b))
  rw [he, negative_action_source, source_positive]

theorem negative_negative_source (r : ℕ) (X : FreeMinus ℂ 0) (T : FreeMinus ℂ r) :
    MInput r (r + 4) (JAdjointInput r (r + 4)
      (tau r (r + 4) (doubleReadout r (r + 4)
        (NormalizedKTypedInputs.negativeCoefficient
          (NormalizedKTypedInputs.negativeVariable 0) r X T)))) =
      assemble (negativeABC r (r + 4)) (WeylResidualTensor.inputs 0 4 r (r + 4) X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.negative_negative r X T a b))
  rw [he, negative_action_source, source_negative]

theorem negative_scalar_source (r : ℕ) (X : MixedInput ℂ 0 0) (T : FreeMinus ℂ r) :
    MInput r (r + 4) (JAdjointInput r (r + 4)
      (tau r (r + 4) (doubleReadout r (r + 4)
        (NormalizedKTypedInputs.negativeCoefficient (.inl ()) r X T)))) =
      assemble (scalarABC r (r + 4)) (WeylResidualTensor.inputs 0 0 r (r + 4) X T) := by
  have he := funext (fun a => funext (fun b => NormalizedKTypedInputs.negative_scalar r X T a b))
  rw [he, negative_action_source, source_scalar, scalar_inputs_read]

/-- SAME original weighted infimum mass sum, with the native product gate. -/
theorem native_mass (r n m : ℕ) (hsum : n + m = 2 * r + 2)
    (hprod : 5 ≤ (n + 1) * (m + 1)) :
    coefficientMass n m ≤ 8 * ((r + 1 : ℕ) : ℝ) :=
  FullCurvatureABCSource.native_bound r n m hsum hprod

theorem positive_native_mass (R : ℕ) :
    coefficientMass (R + 4) R ≤ 8 * ((R + 2 : ℕ) : ℝ) := by
  apply native_mass (R + 1) (R + 4) R (by omega)
  exact Nat.mul_le_mul (by omega : 5 ≤ (R + 4) + 1) (by omega : 1 ≤ R + 1)

theorem negative_native_mass (R : ℕ) :
    coefficientMass R (R + 4) ≤ 8 * ((R + 2 : ℕ) : ℝ) := by
  apply native_mass (R + 1) R (R + 4) (by omega)
  have h := Nat.mul_le_mul (by omega : 1 ≤ R + 1) (by omega : 5 ≤ (R + 4) + 1)
  simpa only [one_mul] using h


/- Full type-word classification and equality-only input/ABC transport. -/

open OriginalQValenceBudget OriginalOrderedCoefficient OriginalOrderedTypePartition
open OrderedBinaryTensorCoefficient OrderedCurvatureFactors ActualContractionTensor

def NativeTypes (r : ℕ) (c : Fin 2) (z : Fin 2 → RecordVariable) : Prop :=
  CurvatureFactor (z 0) ∧ recordType (z 1) = .inr (r, c)

abbrev targetVariable (r : ℕ) (c : Fin 2) : RecordVariable := .inr ⟨r, (c, (0, 0))⟩

private theorem read_ne_type (z : RecordVariable)
    (V : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable)
    (h : recordType x ≠ recordType z) : componentRead z V x = 0 := by
  classical
  unfold componentRead
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro he
  apply h
  rw [he, recordType_componentVariable]

private theorem read_curvature_zero (z : RecordVariable)
    (V : MixedInput ℂ (leftValence z) (rightValence z)) (hz : ¬ CurvatureFactor z)
    (x : RecordVariable) (hx : CurvatureFactor x) : componentRead z V x = 0 := by
  apply read_ne_type z V x
  intro he
  apply hz
  rcases z with u | ⟨j, q⟩
  · trivial
  · rcases x with v | ⟨i, p⟩
    · cases he
    · change i = 0 at hx
      have hij : i = j := congrArg Prod.fst (Sum.inr.inj he)
      change j = 0
      omega

private theorem K_read_zero (a b : Index) (r : ℕ) (q : ProjectionRow r)
    (z : Fin 2 → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (hn : ¬ NativeTypes r q.1 z) :
    NormalizedKCoefficients.KcoefficientMap a b r q
      (componentRead (z 0) (V 0)) (componentRead (z 1) (V 1)) = 0 := by
  by_cases hf : CurvatureFactor (z 0)
  · have ht : recordType (z 1) ≠ .inr (r, q.1) := fun h => hn ⟨hf, h⟩
    have he := NormalizedKCoefficients.KcoefficientMap_curvature_target_congr a b r q
      (componentRead (z 0) (V 0)) (componentRead (z 0) (V 0))
      (componentRead (z 1) (V 1)) 0 (fun _ _ => rfl)
      (fun k => read_ne_type (z 1) (V 1) (.inr ⟨r, (q.1, k)⟩)
        (fun h => ht h.symm))
    simpa only [map_zero] using he
  · have he := NormalizedKCoefficients.KcoefficientMap_curvature_target_congr a b r q
      (componentRead (z 0) (V 0)) 0
      (componentRead (z 1) (V 1)) (componentRead (z 1) (V 1))
      (read_curvature_zero (z 0) (V 0) hf) (fun _ => rfl)
    simpa only [map_zero, LinearMap.zero_apply] using he

/-- Any binary full coefficient of the wrong ordered type is zero, on
every independent input, without a noncancellation premise. -/
theorem positive_wrong_type_zero (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (hn : ¬ NativeTypes r 0 z) : NormalizedKFullCoefficient.plusCoefficient z a b r V = 0 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [NormalizedKFullCoefficient.plus_binary_component]
  simpa only [map_zero] using K_read_zero a b r (0, (i, j)) z V hn

theorem negative_wrong_type_zero (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (hn : ¬ NativeTypes r 1 z) : NormalizedKFullCoefficient.minusCoefficient z a b r V = 0 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [NormalizedKFullCoefficient.minus_binary_component]
  simpa only [map_zero] using K_read_zero a b r (1, (j, i)) z V hn

theorem positive_nonzero_native (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : NormalizedKFullCoefficient.plusCoefficient z a b r V ≠ 0) : NativeTypes r 0 z := by
  by_contra hn
  exact h (positive_wrong_type_zero z a b r V hn)

theorem negative_nonzero_native (z : Fin 2 → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : NormalizedKFullCoefficient.minusCoefficient z a b r V ≠ 0) : NativeTypes r 1 z := by
  by_contra hn
  exact h (negative_wrong_type_zero z a b r V hn)

theorem positive_nonzero_arity {d : ℕ} (z : Fin d → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : NormalizedKFullCoefficient.plusCoefficient z a b r V ≠ 0) : d = 2 := by
  by_contra hd
  exact h (NormalizedKFullCoefficient.plus_nonbinary_zero z a b r hd V)

theorem negative_nonzero_arity {d : ℕ} (z : Fin d → RecordVariable) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : NormalizedKFullCoefficient.minusCoefficient z a b r V ≠ 0) : d = 2 := by
  by_contra hd
  exact h (NormalizedKFullCoefficient.minus_nonbinary_zero z a b r hd V)

/-- Every admissible ordered type word is one of the three original
first-input types followed by the same native target. -/
theorem native_type_cases (r : ℕ) (c : Fin 2) (z : Fin 2 → RecordVariable)
    (h : NativeTypes r c z) :
    (∀ i, recordType (z i) =
      recordType (![NormalizedKTypedInputs.positiveVariable 0, targetVariable r c] i)) ∨
    (∀ i, recordType (z i) =
      recordType (![NormalizedKTypedInputs.negativeVariable 0, targetVariable r c] i)) ∨
    (∀ i, recordType (z i) = recordType (![.inl (), targetVariable r c] i)) := by
  obtain ⟨hf, ht⟩ := h
  rcases he : z 0 with u | ⟨j, d, k⟩
  · right
    right
    intro i
    fin_cases i
    · change recordType (z 0) = .inl ()
      rw [he]
      rfl
    · exact ht
  · have hj : j = 0 := by simpa only [he, CurvatureFactor] using hf
    subst j
    fin_cases d
    · left
      intro i
      fin_cases i
      · change recordType (z 0) = .inr (0, 0)
        rw [he]
        rfl
      · exact ht
    · right
      left
      intro i
      fin_cases i
      · change recordType (z 0) = .inr (0, 1)
        rw [he]
        rfl
      · exact ht

/-- Record type equality implies equality of BOTH original physical spin ranks. -/
theorem type_valences (z w : RecordVariable) (h : recordType z = recordType w) :
    (leftValence z, rightValence z) = (leftValence w, rightValence w) := by
  rcases z with u | ⟨r, c, k⟩
  · rcases w with v | ⟨j, d, l⟩
    · cases u
      cases v
      rfl
    · cases h
  · rcases w with v | ⟨j, d, l⟩
    · cases h
    · have he : (r, c) = (j, d) := Sum.inr.inj h
      have hr : r = j := congrArg Prod.fst he
      subst j
      have hc : c = d := congrArg Prod.snd he
      subst d
      rfl

theorem componentRead_type_cast (z w : RecordVariable) (h : recordType z = recordType w)
    (U : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable) :
    componentRead w (castTensor (congrArg Prod.fst (type_valences z w h))
      (congrArg Prod.snd (type_valences z w h)) U) x = componentRead z U x := by
  rcases z with u | ⟨r, c, k⟩
  · rcases w with v | ⟨j, d, l⟩
    · cases u
      cases v
      rfl
    · cases h
  · rcases w with v | ⟨j, d, l⟩
    · cases h
    · have he : (r, c) = (j, d) := Sum.inr.inj h
      have hr : r = j := congrArg Prod.fst he
      subst j
      have hc : c = d := congrArg Prod.snd he
      subst d
      rfl

def pullTypeInputs {d : ℕ} (z w : Fin d → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)) := fun i =>
  castTensor (congrArg Prod.fst (type_valences (z i) (w i) (h i))).symm
    (congrArg Prod.snd (type_valences (z i) (w i) (h i))).symm (V i)

/-- Dummy component-label changes preserve the original full coefficient on
EVERY independent input after equality-only rank transport. -/
theorem positive_type_transport (z w : Fin 2 → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i)) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    NormalizedKFullCoefficient.plusCoefficient z a b r (pullTypeInputs z w h V) =
      NormalizedKFullCoefficient.plusCoefficient w a b r V := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [NormalizedKFullCoefficient.plus_binary_component, NormalizedKFullCoefficient.plus_binary_component]
  apply NormalizedKCoefficients.KcoefficientMap_curvature_target_congr
  · intro x _
    simpa only [pullTypeInputs] using
      componentRead_type_cast (w 0) (z 0) (h 0).symm (V 0) x
  · intro k
    simpa only [pullTypeInputs] using
      componentRead_type_cast (w 1) (z 1) (h 1).symm (V 1) (.inr ⟨r, (0, k)⟩)

theorem negative_type_transport (z w : Fin 2 → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i)) (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    NormalizedKFullCoefficient.minusCoefficient z a b r (pullTypeInputs z w h V) =
      NormalizedKFullCoefficient.minusCoefficient w a b r V := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [NormalizedKFullCoefficient.minus_binary_component, NormalizedKFullCoefficient.minus_binary_component]
  apply NormalizedKCoefficients.KcoefficientMap_curvature_target_congr
  · intro x _
    simpa only [pullTypeInputs] using
      componentRead_type_cast (w 0) (z 0) (h 0).symm (V 0) x
  · intro k
    simpa only [pullTypeInputs] using
      componentRead_type_cast (w 1) (z 1) (h 1).symm (V 1) (.inr ⟨r, (1, k)⟩)

/-- Pure equality transport of the ORIGINAL ABC span, preserving its mass. -/
def transportABC {d n m : ℕ} {p q p' q' : Fin d → ℕ}
    (hp : p = p') (hq : q = q') (B : Blocks p q n m) : Blocks p' q' n m := hp ▸ hq ▸ B

theorem transportABC_mass {d n m : ℕ} {p q p' q' : Fin d → ℕ}
    (hp : p = p') (hq : q = q') (B : Blocks p q n m) :
    mass (transportABC hp hq B) = mass B := by
  cases hp
  cases hq
  rfl

theorem assemble_transportABC {d n m : ℕ} {p q p' q' : Fin d → ℕ}
    (hp : p = p') (hq : q = q') (B : Blocks p q n m)
    (V : ∀ i, MixedInput ℂ (p' i) (q' i)) :
    assemble (transportABC hp hq B) V =
      assemble B (fun i => castTensor (congrFun hp i).symm (congrFun hq i).symm (V i)) := by
  cases hp
  cases hq
  rfl

def typeTransportABC {d n m : ℕ} (z w : Fin d → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (B : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m) :
    Blocks (fun i => leftValence (w i)) (fun i => rightValence (w i)) n m :=
  transportABC (funext (fun i => congrArg Prod.fst (type_valences (z i) (w i) (h i))))
    (funext (fun i => congrArg Prod.snd (type_valences (z i) (w i) (h i)))) B

theorem typeTransportABC_mass {d n m : ℕ} (z w : Fin d → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (B : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m) :
    mass (typeTransportABC z w h B) = mass B := transportABC_mass _ _ B

theorem assemble_typeTransportABC {d n m : ℕ} (z w : Fin d → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (B : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    assemble (typeTransportABC z w h B) V = assemble B (pullTypeInputs z w h V) := by
  exact assemble_transportABC _ _ B V


/- Unconditional full-input ABC witnesses for EVERY arity and type word. -/

private theorem restoration_zero (n m p q : ℕ)
    (F : MixedInput ℂ p q → Index → MixedInput ℂ (n + 1) (m + 1))
    (hF : ∀ U, ‖outerTensor (n + 1) (m + 1) (F U)‖ ≤ 2 * fullNorm p q U) :
    F 0 = 0 := by
  have h0 : fullNorm p q (0 : MixedInput ℂ p q) = 0 :=
    (fullNorm_eq_zero_iff p q _).mpr rfl
  have hn := hF 0
  rw [h0, mul_zero] at hn
  have he : outerTensor (n + 1) (m + 1) (F 0) = 0 :=
    norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have hz : outerTensor (n + 1) (m + 1)
      (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    simpa only [zero_smul] using outerTensor_smul (n + 1) (m + 1)
      (0 : ℂ) (0 : Index → MixedInput ℂ (n + 1) (m + 1))
  exact outerTensor_injective (n + 1) (m + 1) (he.trans hz.symm)

/-- Zero original ABC blocks evaluate to zero at ANY arity and valence.
No valence-budget premise is imposed on an arbitrary wrong-type word. -/
theorem assemble_zero_blocks {d n m : ℕ} (p q : Fin d → ℕ)
    (V : ∀ i, MixedInput ℂ (p i) (q i)) : assemble (0 : Blocks p q n m) V = 0 := by
  have hA := restoration_zero n m n (m + 2) (restoreA n m) (restoreA_norm_le n m)
  have hB := restoration_zero n m (n + 2) m (restoreB n m) (restoreB_norm_le n m)
  have hC := restoration_zero n m n m (restoreC n m) (restoreC_norm_le n m)
  change restoreA n m 0 + restoreB n m 0 + restoreC n m 0 = 0
  simp only [hA, hB, hC, add_zero]

/-- This is exactly the original typed operator, not a replacement source. -/
def transferredImage (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  MInput n m (JAdjointInput n m (tau n m (doubleReadout n m F)))

private theorem transferredImage_zero (n m : ℕ) :
    transferredImage n m (0 : Index → Index → MixedInput ℂ n m) = 0 := by
  have hd : doubleReadout n m (0 : Index → Index → MixedInput ℂ n m) = 0 := by
    ext x
    change (fullTensor n m (0 : MixedInput ℂ n m)) x.2.2 = 0
    simp
  have hJ : JAdjointInput n m (0 : EuclideanSpace ℂ (DoubleIndex n m)) = 0 := by
    simpa only [zero_smul] using JAdjoint_smul n m (0 : ℂ)
      (0 : EuclideanSpace ℂ (DoubleIndex n m))
  have hM := MInput_add n m 0 0
  simp only [zero_add] at hM
  have hM0 : MInput n m (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    funext a
    apply mixedComponent_ext ℂ
    intro i j
    have he := congrArg (fun D : Index → MixedInput ℂ (n + 1) (m + 1) =>
      mixedComponent ℂ (n + 1) (m + 1) i j (D a)) hM
    simp only [Pi.add_apply, map_add] at he
    have hz : mixedComponent ℂ (n + 1) (m + 1) i j (MInput n m 0 a) = 0 := by
      have hs : mixedComponent ℂ (n + 1) (m + 1) i j (MInput n m 0 a) +
          mixedComponent ℂ (n + 1) (m + 1) i j (MInput n m 0 a) =
          mixedComponent ℂ (n + 1) (m + 1) i j (MInput n m 0 a) + 0 := by
        simpa only [add_zero] using he.symm
      exact add_left_cancel hs
    exact hz.trans ((mixedComponent ℂ (n + 1) (m + 1) i j).map_zero).symm
  unfold transferredImage
  rw [hd, map_zero, hJ, hM0]

def positiveImage {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → MixedInput ℂ (r + 4 + 1) (r + 1) :=
  transferredImage (r + 4) r (fun a b => NormalizedKFullCoefficient.plusCoefficient z a b r V)

def negativeImage {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → MixedInput ℂ (r + 1) (r + 4 + 1) :=
  transferredImage r (r + 4) (fun a b => NormalizedKFullCoefficient.minusCoefficient z a b r V)

private theorem binaryInputs_eta (x y : RecordVariable)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![x, y] i)) (rightValence (![x, y] i))) :
    NormalizedKTypedInputs.binaryInputs x y (V 0) (V 1) = V := by
  funext i
  fin_cases i <;> rfl

/-- Restore the original ordered two-input coefficient spaces from their
literal vector ranks, using only equality of those ranks. -/
def binaryABC (x y : RecordVariable) {n m : ℕ}
    (B : Blocks ![leftValence x, leftValence y] ![rightValence x, rightValence y] n m) :
    Blocks (fun i => leftValence (![x, y] i)) (fun i => rightValence (![x, y] i)) n m :=
  transportABC (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl) B

theorem binaryABC_mass (x y : RecordVariable) {n m : ℕ}
    (B : Blocks ![leftValence x, leftValence y] ![rightValence x, rightValence y] n m) :
    mass (binaryABC x y B) = mass B := transportABC_mass _ _ B

theorem assemble_binaryABC (x y : RecordVariable) {n m : ℕ}
    (B : Blocks ![leftValence x, leftValence y] ![rightValence x, rightValence y] n m)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![x, y] i)) (rightValence (![x, y] i))) :
    assemble (binaryABC x y B) V =
      assemble B (WeylResidualTensor.inputs (leftValence x) (rightValence x)
        (leftValence y) (rightValence y) (V 0) (V 1)) := by
  rw [binaryABC, assemble_transportABC]
  apply congrArg (assemble B)
  funext i
  fin_cases i <;> rfl

private theorem positive_canonical_image (x : RecordVariable) (r : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ
      (leftValence (![x, NormalizedKTypedInputs.positiveVariable r] i))
      (rightValence (![x, NormalizedKTypedInputs.positiveVariable r] i))) :
    positiveImage ![x, NormalizedKTypedInputs.positiveVariable r] r V =
      transferredImage (r + 4) r (NormalizedKTypedInputs.positiveCoefficient x r (V 0) (V 1)) := by
  have he : (fun a b => NormalizedKFullCoefficient.plusCoefficient
      ![x, NormalizedKTypedInputs.positiveVariable r] a b r V) =
      NormalizedKTypedInputs.positiveCoefficient x r (V 0) (V 1) := by
    funext a b
    exact congrArg (fun U => NormalizedKFullCoefficient.plusCoefficient
      ![x, NormalizedKTypedInputs.positiveVariable r] a b r U)
      (binaryInputs_eta x (NormalizedKTypedInputs.positiveVariable r) V).symm
  unfold positiveImage
  rw [he]

private theorem negative_canonical_image (x : RecordVariable) (r : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ
      (leftValence (![x, NormalizedKTypedInputs.negativeVariable r] i))
      (rightValence (![x, NormalizedKTypedInputs.negativeVariable r] i))) :
    negativeImage ![x, NormalizedKTypedInputs.negativeVariable r] r V =
      transferredImage r (r + 4) (NormalizedKTypedInputs.negativeCoefficient x r (V 0) (V 1)) := by
  have he : (fun a b => NormalizedKFullCoefficient.minusCoefficient
      ![x, NormalizedKTypedInputs.negativeVariable r] a b r V) =
      NormalizedKTypedInputs.negativeCoefficient x r (V 0) (V 1) := by
    funext a b
    exact congrArg (fun U => NormalizedKFullCoefficient.minusCoefficient
      ![x, NormalizedKTypedInputs.negativeVariable r] a b r U)
      (binaryInputs_eta x (NormalizedKTypedInputs.negativeVariable r) V).symm
  unfold negativeImage
  rw [he]

private theorem positiveImage_type_transport (w z : Fin 2 → RecordVariable)
    (h : ∀ i, recordType (w i) = recordType (z i)) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    positiveImage w r (pullTypeInputs w z h V) = positiveImage z r V := by
  have he : (fun a b => NormalizedKFullCoefficient.plusCoefficient w a b r (pullTypeInputs w z h V)) =
      (fun a b => NormalizedKFullCoefficient.plusCoefficient z a b r V) := by
    funext a b
    exact positive_type_transport w z h a b r V
  unfold positiveImage
  rw [he]

private theorem negativeImage_type_transport (w z : Fin 2 → RecordVariable)
    (h : ∀ i, recordType (w i) = recordType (z i)) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    negativeImage w r (pullTypeInputs w z h V) = negativeImage z r V := by
  have he : (fun a b => NormalizedKFullCoefficient.minusCoefficient w a b r (pullTypeInputs w z h V)) =
      (fun a b => NormalizedKFullCoefficient.minusCoefficient z a b r V) := by
    funext a b
    exact negative_type_transport w z h a b r V
  unfold negativeImage
  rw [he]

private theorem positive_positive_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.positiveVariable R] i))
      (rightValence (![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.positiveVariable R] i))) :
    assemble (binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.positiveVariable R) (positiveABC (R + 4) R)) V =
      positiveImage ![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.positiveVariable R] R V := by
  exact (assemble_binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.positiveVariable R) (positiveABC (R + 4) R) V).trans
    ((positive_positive_source R (V 0) (V 1)).symm.trans
      (positive_canonical_image (NormalizedKTypedInputs.positiveVariable 0) R V).symm)

private theorem positive_negative_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.positiveVariable R] i))
      (rightValence (![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.positiveVariable R] i))) :
    assemble (binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.positiveVariable R) (negativeABC (R + 4) R)) V =
      positiveImage ![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.positiveVariable R] R V := by
  exact (assemble_binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.positiveVariable R) (negativeABC (R + 4) R) V).trans
    ((positive_negative_source R (V 0) (V 1)).symm.trans
      (positive_canonical_image (NormalizedKTypedInputs.negativeVariable 0) R V).symm)

private theorem positive_scalar_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![.inl (), NormalizedKTypedInputs.positiveVariable R] i))
      (rightValence (![.inl (), NormalizedKTypedInputs.positiveVariable R] i))) :
    assemble (binaryABC (.inl ()) (NormalizedKTypedInputs.positiveVariable R) (scalarABC (R + 4) R)) V =
      positiveImage ![.inl (), NormalizedKTypedInputs.positiveVariable R] R V := by
  exact (assemble_binaryABC (.inl ()) (NormalizedKTypedInputs.positiveVariable R) (scalarABC (R + 4) R) V).trans
    ((positive_scalar_source R (V 0) (V 1)).symm.trans
      (positive_canonical_image (.inl ()) R V).symm)

private theorem negative_positive_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.negativeVariable R] i))
      (rightValence (![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.negativeVariable R] i))) :
    assemble (binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.negativeVariable R) (positiveABC R (R + 4))) V =
      negativeImage ![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.negativeVariable R] R V := by
  exact (assemble_binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.negativeVariable R) (positiveABC R (R + 4)) V).trans
    ((negative_positive_source R (V 0) (V 1)).symm.trans
      (negative_canonical_image (NormalizedKTypedInputs.positiveVariable 0) R V).symm)

private theorem negative_negative_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.negativeVariable R] i))
      (rightValence (![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.negativeVariable R] i))) :
    assemble (binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.negativeVariable R) (negativeABC R (R + 4))) V =
      negativeImage ![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.negativeVariable R] R V := by
  exact (assemble_binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.negativeVariable R) (negativeABC R (R + 4)) V).trans
    ((negative_negative_source R (V 0) (V 1)).symm.trans
      (negative_canonical_image (NormalizedKTypedInputs.negativeVariable 0) R V).symm)

private theorem negative_scalar_native (R : ℕ)
    (V : ∀ i : Fin 2, MixedInput ℂ (leftValence (![.inl (), NormalizedKTypedInputs.negativeVariable R] i))
      (rightValence (![.inl (), NormalizedKTypedInputs.negativeVariable R] i))) :
    assemble (binaryABC (.inl ()) (NormalizedKTypedInputs.negativeVariable R) (scalarABC R (R + 4))) V =
      negativeImage ![.inl (), NormalizedKTypedInputs.negativeVariable R] R V := by
  exact (assemble_binaryABC (.inl ()) (NormalizedKTypedInputs.negativeVariable R) (scalarABC R (R + 4)) V).trans
    ((negative_scalar_source R (V 0) (V 1)).symm.trans
      (negative_canonical_image (.inl ()) R V).symm)


private theorem positive_mass_part (n m : ℕ) :
    mass (positiveABC n m) ≤ coefficientMass n m := by
  unfold coefficientMass
  linarith [mass_nonneg (negativeABC n m), mass_nonneg (scalarABC n m)]

private theorem negative_mass_part (n m : ℕ) :
    mass (negativeABC n m) ≤ coefficientMass n m := by
  unfold coefficientMass
  linarith [mass_nonneg (positiveABC n m), mass_nonneg (scalarABC n m)]

private theorem scalar_mass_part (n m : ℕ) :
    mass (scalarABC n m) ≤ coefficientMass n m := by
  unfold coefficientMass
  linarith [mass_nonneg (positiveABC n m), mass_nonneg (negativeABC n m)]

private theorem coefficientMass_nonneg (n m : ℕ) : 0 ≤ coefficientMass n m :=
  add_nonneg (add_nonneg (mass_nonneg (positiveABC n m))
    (mass_nonneg (negativeABC n m))) (mass_nonneg (scalarABC n m))

private theorem witness_transport {d n m : ℕ} (w z : Fin d → RecordVariable)
    (h : ∀ i, recordType (w i) = recordType (z i))
    (F : (∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) →
      Index → MixedInput ℂ (n + 1) (m + 1))
    (G : (∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) →
      Index → MixedInput ℂ (n + 1) (m + 1))
    (hF : ∀ V, F (pullTypeInputs w z h V) = G V)
    (B : Blocks (fun i => leftValence (w i)) (fun i => rightValence (w i)) n m)
    (hB : ∀ U, assemble B U = F U) (C : ℝ) (hm : mass B ≤ C) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m,
      (∀ V, assemble E V = G V) ∧ mass E ≤ C := by
  refine ⟨typeTransportABC w z h B, ?_, ?_⟩
  · intro V
    rw [assemble_typeTransportABC, hB, hF]
  · rw [typeTransportABC_mass]
    exact hm

private theorem zero_witness {d n m : ℕ} (z : Fin d → RecordVariable)
    (G : (∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) →
      Index → MixedInput ℂ (n + 1) (m + 1))
    (hG : ∀ V, G V = 0) (C : ℝ) (hC : 0 ≤ C) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m,
      (∀ V, assemble E V = G V) ∧ mass E ≤ C := by
  refine ⟨0, ?_, ?_⟩
  · intro V
    rw [assemble_zero_blocks, hG V]
  · simpa only [mass_zero] using hC

/-- Unconditional witness for EVERY original ordered input word and arity,
including scalar/repeated labels/zero branches, on ALL independent full inputs.
Its mass is the SAME original weighted ABCAtomicMass.mass. -/
theorem exists_positive_ABC {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (R + 4) R,
      (∀ V, assemble E V = positiveImage z R V) ∧ mass E ≤ coefficientMass (R + 4) R := by
  classical
  by_cases hd : d = 2
  · subst d
    by_cases hn : NativeTypes R 0 z
    · rcases native_type_cases R 0 z hn with h | h | h
      · let w : Fin 2 → RecordVariable := ![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.positiveVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (positiveImage w R) (positiveImage z R)
          (positiveImage_type_transport w z ht R)
          (binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.positiveVariable R) (positiveABC (R + 4) R))
          (positive_positive_native R) (coefficientMass (R + 4) R)
          ((binaryABC_mass (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.positiveVariable R) (positiveABC (R + 4) R)).le.trans
            (positive_mass_part (R + 4) R))
      · let w : Fin 2 → RecordVariable := ![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.positiveVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (positiveImage w R) (positiveImage z R)
          (positiveImage_type_transport w z ht R)
          (binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.positiveVariable R) (negativeABC (R + 4) R))
          (positive_negative_native R) (coefficientMass (R + 4) R)
          ((binaryABC_mass (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.positiveVariable R) (negativeABC (R + 4) R)).le.trans
            (negative_mass_part (R + 4) R))
      · let w : Fin 2 → RecordVariable := ![.inl (), NormalizedKTypedInputs.positiveVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (positiveImage w R) (positiveImage z R)
          (positiveImage_type_transport w z ht R)
          (binaryABC (.inl ()) (NormalizedKTypedInputs.positiveVariable R) (scalarABC (R + 4) R))
          (positive_scalar_native R) (coefficientMass (R + 4) R)
          ((binaryABC_mass (.inl ()) (NormalizedKTypedInputs.positiveVariable R) (scalarABC (R + 4) R)).le.trans
            (scalar_mass_part (R + 4) R))
    · apply zero_witness z (positiveImage z R) ?_ _ (coefficientMass_nonneg (R + 4) R)
      intro V
      have hF : (fun a b => NormalizedKFullCoefficient.plusCoefficient z a b R V) = 0 := by
        funext a b
        exact positive_wrong_type_zero z a b R V hn
      unfold positiveImage
      rw [hF, transferredImage_zero]
  · apply zero_witness z (positiveImage z R) ?_ _ (coefficientMass_nonneg (R + 4) R)
    intro V
    have hF : (fun a b => NormalizedKFullCoefficient.plusCoefficient z a b R V) = 0 := by
      funext a b
      exact NormalizedKFullCoefficient.plus_nonbinary_zero z a b R hd V
    unfold positiveImage
    rw [hF, transferredImage_zero]

/-- Original structural linear bound for that SAME full coefficient witness. -/
theorem exists_positive_ABC_linear_bound {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (R + 4) R,
      (∀ V, assemble E V = positiveImage z R V) ∧ mass E ≤ 8 * ((R + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_positive_ABC z R
  exact ⟨E, he, hm.trans (positive_native_mass R)⟩

/-- Unconditional witness for EVERY original ordered input word and arity,
including scalar/repeated labels/zero branches, on ALL independent full inputs.
Its mass is the SAME original weighted ABCAtomicMass.mass. -/
theorem exists_negative_ABC {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) R (R + 4),
      (∀ V, assemble E V = negativeImage z R V) ∧ mass E ≤ coefficientMass R (R + 4) := by
  classical
  by_cases hd : d = 2
  · subst d
    by_cases hn : NativeTypes R 1 z
    · rcases native_type_cases R 1 z hn with h | h | h
      · let w : Fin 2 → RecordVariable := ![NormalizedKTypedInputs.positiveVariable 0, NormalizedKTypedInputs.negativeVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (negativeImage w R) (negativeImage z R)
          (negativeImage_type_transport w z ht R)
          (binaryABC (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.negativeVariable R) (positiveABC R (R + 4)))
          (negative_positive_native R) (coefficientMass R (R + 4))
          ((binaryABC_mass (NormalizedKTypedInputs.positiveVariable 0) (NormalizedKTypedInputs.negativeVariable R) (positiveABC R (R + 4))).le.trans
            (positive_mass_part R (R + 4)))
      · let w : Fin 2 → RecordVariable := ![NormalizedKTypedInputs.negativeVariable 0, NormalizedKTypedInputs.negativeVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (negativeImage w R) (negativeImage z R)
          (negativeImage_type_transport w z ht R)
          (binaryABC (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.negativeVariable R) (negativeABC R (R + 4)))
          (negative_negative_native R) (coefficientMass R (R + 4))
          ((binaryABC_mass (NormalizedKTypedInputs.negativeVariable 0) (NormalizedKTypedInputs.negativeVariable R) (negativeABC R (R + 4))).le.trans
            (negative_mass_part R (R + 4)))
      · let w : Fin 2 → RecordVariable := ![.inl (), NormalizedKTypedInputs.negativeVariable R]
        have ht : ∀ i, recordType (w i) = recordType (z i) := fun i => (h i).symm
        exact witness_transport w z ht (negativeImage w R) (negativeImage z R)
          (negativeImage_type_transport w z ht R)
          (binaryABC (.inl ()) (NormalizedKTypedInputs.negativeVariable R) (scalarABC R (R + 4)))
          (negative_scalar_native R) (coefficientMass R (R + 4))
          ((binaryABC_mass (.inl ()) (NormalizedKTypedInputs.negativeVariable R) (scalarABC R (R + 4))).le.trans
            (scalar_mass_part R (R + 4)))
    · apply zero_witness z (negativeImage z R) ?_ _ (coefficientMass_nonneg R (R + 4))
      intro V
      have hF : (fun a b => NormalizedKFullCoefficient.minusCoefficient z a b R V) = 0 := by
        funext a b
        exact negative_wrong_type_zero z a b R V hn
      unfold negativeImage
      rw [hF, transferredImage_zero]
  · apply zero_witness z (negativeImage z R) ?_ _ (coefficientMass_nonneg R (R + 4))
    intro V
    have hF : (fun a b => NormalizedKFullCoefficient.minusCoefficient z a b R V) = 0 := by
      funext a b
      exact NormalizedKFullCoefficient.minus_nonbinary_zero z a b R hd V
    unfold negativeImage
    rw [hF, transferredImage_zero]

/-- Original structural linear bound for that SAME full coefficient witness. -/
theorem exists_negative_ABC_linear_bound {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) R (R + 4),
      (∀ V, assemble E V = negativeImage z R V) ∧ mass E ≤ 8 * ((R + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_negative_ABC z R
  exact ⟨E, he, hm.trans (negative_native_mass R)⟩

/- SIGNED CURVATURE SOURCE BRIDGE: independent occurrence inputs. -/

open OrderedWordExpansion OrderedCurvatureFactors NormalizedKWords NormalizedKCoefficients
open OriginalRecordPolynomialIdentities OriginalCurvatureRecordAction OriginalKPolynomialSource
open CurvatureEpsilonFormula TwoSpinSlotAction

private theorem plusWeyl_swap (ψ : SymmetricFour ℂ) (a b : Index) :
    plusWeyl ψ b a = -plusWeyl ψ a b := by
  funext i j
  change plusWeyl ψ b a i j = -plusWeyl ψ a b i j
  simp only [plusWeyl, epsilonLower_swap b.2 a.2,
    component_swap01 ψ a.1 b.1, neg_mul]

private theorem minusWeyl_swap (ψ : SymmetricFour ℂ) (a b : Index) :
    minusWeyl ψ b a = -minusWeyl ψ a b := by
  funext i j
  change minusWeyl ψ b a i j = -minusWeyl ψ a b i j
  simp only [minusWeyl, epsilonLower_swap b.1 a.1,
    component_swap01 ψ a.2 b.2, neg_mul]

private theorem plusScalar_swap (a b : Index) : plusScalar b a = -plusScalar a b := by
  funext i j
  change plusScalar b a i j = -plusScalar a b i j
  simp only [plusScalar]
  ring

private theorem minusScalar_swap (a b : Index) : minusScalar b a = -minusScalar a b := by
  funext i j
  change minusScalar b a i j = -minusScalar a b i j
  simp only [minusScalar]
  ring

private theorem evaluate_plusSpinWord_swap (x : RecordVariable → ℂ) (a b : Index)
    (i j : SpinIndex) :
    evaluate x (plusSpinWord b a i j) = -evaluate x (plusSpinWord a b i j) := by
  have h : spinPlus (assignmentLists x) (x (.inl ())) b a =
      -spinPlus (assignmentLists x) (x (.inl ())) a b := by
    rw [spinPlus_epsilon, spinPlus_epsilon, plusWeyl_swap, plusScalar_swap,
      smul_neg, neg_add]
  have hij : spinPlus (assignmentLists x) (x (.inl ())) b a i j =
      -spinPlus (assignmentLists x) (x (.inl ())) a b i j := congrFun (congrFun h i) j
  simpa only [← evaluate_plusSpinWord, recordAssignment_assignmentLists] using hij

private theorem evaluate_minusSpinWord_swap (x : RecordVariable → ℂ) (a b : Index)
    (i j : SpinIndex) :
    evaluate x (minusSpinWord b a i j) = -evaluate x (minusSpinWord a b i j) := by
  have h : spinMinus (assignmentLists x) (x (.inl ())) b a =
      -spinMinus (assignmentLists x) (x (.inl ())) a b := by
    rw [spinMinus_epsilon, spinMinus_epsilon, minusWeyl_swap, minusScalar_swap,
      smul_neg, neg_add]
  have hij : spinMinus (assignmentLists x) (x (.inl ())) b a i j =
      -spinMinus (assignmentLists x) (x (.inl ())) a b i j := congrFun (congrFun h i) j
  simpa only [← evaluate_minusSpinWord, recordAssignment_assignmentLists] using hij

private theorem action_pointwise_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A B C D : SpinConnectionAlgebra.SpinMatrix)
    (hC : ∀ i j, C i j = -A i j) (hD : ∀ i j, D i j = -B i j)
    (T : NestedFreeProjection.BiArray ι κ) (u : ι → SpinIndex) (p : κ → SpinIndex) :
    action C D T u p = -action A B T u p := by
  change (∑ s : ι, ∑ e : SpinIndex, C e (u s) * T (Function.update u s e) p) +
      (∑ s : κ, ∑ e : SpinIndex, D e (p s) * T u (Function.update p s e)) =
    -((∑ s : ι, ∑ e : SpinIndex, A e (u s) * T (Function.update u s e) p) +
      (∑ s : κ, ∑ e : SpinIndex, B e (p s) * T u (Function.update p s e)))
  simp only [hC, hD,
    neg_mul, Finset.sum_neg_distrib, neg_add]

/-- Outer-index antisymmetry of the original TWO-INDEPENDENT-input coefficient
map. Only the curvature occurrence is realized by assignmentLists; the target
occurrence y stays arbitrary and independent, also at rank zero. -/
theorem coefficientMap_swap (a b : Index) (r : ℕ) (q : ProjectionRow r)
    (x y : RecordVariable → ℂ) :
    KcoefficientMap b a r q x y = -KcoefficientMap a b r q x y := by
  rcases q with ⟨c, k⟩
  fin_cases c <;>
    change bilinearEvaluate x y (pairedWord _ _ r _
      (HighestSpinor.canonical k.1) (canonicalSlots k.2)) =
      -bilinearEvaluate x y (pairedWord _ _ r _
        (HighestSpinor.canonical k.1) (canonicalSlots k.2))
  · rw [NormalizedKIndependentAction.bilinear_pairedWord _ _ _ _
      (plusSpinWord_singleton b a) (minusSpinWord_singleton b a),
      NormalizedKIndependentAction.bilinear_pairedWord _ _ _ _
        (plusSpinWord_singleton a b) (minusSpinWord_singleton a b)]
    exact action_pointwise_neg _ _ _ _ (evaluate_plusSpinWord_swap x a b)
      (evaluate_minusSpinWord_swap x a b) _ _ _
  · rw [NormalizedKIndependentAction.bilinear_pairedWord _ _ _ _
      (minusSpinWord_singleton b a) (plusSpinWord_singleton b a),
      NormalizedKIndependentAction.bilinear_pairedWord _ _ _ _
        (minusSpinWord_singleton a b) (plusSpinWord_singleton a b)]
    exact action_pointwise_neg _ _ _ _ (evaluate_minusSpinWord_swap x a b)
      (evaluate_plusSpinWord_swap x a b) _ _ _

private theorem mixedComponent_neg (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1))
    (T : MixedInput ℂ n m) :
    mixedComponent ℂ n m i j (-T) = -mixedComponent ℂ n m i j T := by
  have h : mixedComponent ℂ n m i j (-T) + mixedComponent ℂ n m i j T = 0 :=
    ((mixedComponent ℂ n m i j).map_add (-T) T).symm.trans
      ((congrArg (mixedComponent ℂ n m i j) (TensorProduct.neg_add_cancel T)).trans
        (mixedComponent ℂ n m i j).map_zero)
  linear_combination h

/-- Every ordered full coefficient, at arbitrary arity and input types, retains
the original curvature antisymmetry on ALL independent occurrence inputs. -/
theorem positive_coefficient_swap {d : ℕ} (z : Fin d → RecordVariable)
    (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    NormalizedKFullCoefficient.plusCoefficient z b a r V =
      -NormalizedKFullCoefficient.plusCoefficient z a b r V := by
  by_cases hd : d = 2
  · subst d
    apply mixedComponent_ext ℂ
    intro i j
    rw [mixedComponent_neg, NormalizedKFullCoefficient.plus_binary_component,
      NormalizedKFullCoefficient.plus_binary_component, coefficientMap_swap]
  · rw [NormalizedKFullCoefficient.plus_nonbinary_zero z b a r hd V,
      NormalizedKFullCoefficient.plus_nonbinary_zero z a b r hd V]
    apply mixedComponent_ext ℂ
    intro i j
    rw [mixedComponent_neg, (mixedComponent ℂ (r + 4) r i j).map_zero, neg_zero]

/-- Negative chirality retains the same antisymmetry with the physical rank swap. -/
theorem negative_coefficient_swap {d : ℕ} (z : Fin d → RecordVariable)
    (a b : Index) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    NormalizedKFullCoefficient.minusCoefficient z b a r V =
      -NormalizedKFullCoefficient.minusCoefficient z a b r V := by
  by_cases hd : d = 2
  · subst d
    apply mixedComponent_ext ℂ
    intro i j
    rw [mixedComponent_neg, NormalizedKFullCoefficient.minus_binary_component,
      NormalizedKFullCoefficient.minus_binary_component, coefficientMap_swap]
  · rw [NormalizedKFullCoefficient.minus_nonbinary_zero z b a r hd V,
      NormalizedKFullCoefficient.minus_nonbinary_zero z a b r hd V]
    apply mixedComponent_ext ℂ
    intro i j
    rw [mixedComponent_neg, (mixedComponent ℂ r (r + 4) i j).map_zero, neg_zero]

private theorem tau_eq_negative_readout (n m : ℕ) (F : Index → Index → MixedInput ℂ n m)
    (hF : ∀ a b, F b a = -F a b) :
    tau n m (doubleReadout n m F) = doubleReadout n m (fun a b => -F a b) := by
  ext x
  change fullTensor n m (F x.2.1 x.1) x.2.2 = fullTensor n m (-F x.1 x.2.1) x.2.2
  rw [hF]

/-- Exact signed source required by the original Spencer recursion: M J* (-K).
There is no extra tau in this source; tau K = -K is proved on full inputs. -/
theorem positive_signed_source {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    MInput (r + 4) r (JAdjointInput (r + 4) r
      (doubleReadout (r + 4) r
        (fun a b => -NormalizedKFullCoefficient.plusCoefficient z a b r V))) =
      positiveImage z r V := by
  unfold positiveImage transferredImage
  rw [tau_eq_negative_readout _ _ _ (fun a b => positive_coefficient_swap z a b r V)]

theorem negative_signed_source {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    MInput r (r + 4) (JAdjointInput r (r + 4)
      (doubleReadout r (r + 4)
        (fun a b => -NormalizedKFullCoefficient.minusCoefficient z a b r V))) =
      negativeImage z r V := by
  unfold negativeImage transferredImage
  rw [tau_eq_negative_readout _ _ _ (fun a b => negative_coefficient_swap z a b r V)]

/-- One ORIGINAL ABC witness, uniform on all independent full inputs, for the
actual NEGATIVE curvature source in the Spencer recursion; SAME linear mass. -/
theorem exists_positive_signed_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
      (∀ V, assemble E V = MInput (r + 4) r (JAdjointInput (r + 4) r
        (doubleReadout (r + 4) r
          (fun a b => -NormalizedKFullCoefficient.plusCoefficient z a b r V)))) ∧
        mass E ≤ 8 * ((r + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_positive_ABC_linear_bound z r
  exact ⟨E, (fun V => (he V).trans (positive_signed_source z r V).symm), hm⟩

theorem exists_negative_signed_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
      (∀ V, assemble E V = MInput r (r + 4) (JAdjointInput r (r + 4)
        (doubleReadout r (r + 4)
          (fun a b => -NormalizedKFullCoefficient.minusCoefficient z a b r V)))) ∧
        mass E ≤ 8 * ((r + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_negative_ABC_linear_bound z r
  exact ⟨E, (fun V => (he V).trans (negative_signed_source z r V).symm), hm⟩

/- ACTUAL ORDERED SPENCER COEFFICIENT APPLICATION: same ABC and same mass. -/

/-- One ORIGINAL ABC coefficient, uniform BEFORE all independent full inputs,
for the actual ordered coefficient of the negative-curvature Spencer WORD.
No span, input-type, noncancellation or diagonal/polarization premise. -/
theorem exists_positive_Spencer_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z (r + 4) r
        (OrderedSpencerFullCoefficients.positiveCurvatureWords r) V) ∧
      mass E ≤ coefficientMass (r + 4) r := by
  obtain ⟨E, he, hm⟩ := exists_positive_ABC z r
  refine ⟨E, ?_, hm⟩
  intro V
  funext a
  exact (congrFun ((he V).trans (positive_signed_source z r V).symm) a).trans
    (OrderedSpencerFullCoefficients.positive_curvature_output z r V a).symm

theorem exists_positive_Spencer_ABC_linear_bound {d : ℕ}
    (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z (r + 4) r
        (OrderedSpencerFullCoefficients.positiveCurvatureWords r) V) ∧
      mass E ≤ 8 * ((r + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_positive_Spencer_ABC z r
  exact ⟨E, he, hm.trans (positive_native_mass r)⟩

/-- The same actual word coefficient and SAME mass contract in the negative
chirality, retaining the physical unprimed/primed component-count exchange. -/
theorem exists_negative_Spencer_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z r (r + 4)
        (OrderedSpencerFullCoefficients.negativeCurvatureWords r) V) ∧
      mass E ≤ coefficientMass r (r + 4) := by
  obtain ⟨E, he, hm⟩ := exists_negative_ABC z r
  refine ⟨E, ?_, hm⟩
  intro V
  funext a
  exact (congrFun ((he V).trans (negative_signed_source z r V).symm) a).trans
    (OrderedSpencerFullCoefficients.negative_curvature_output z r V a).symm

theorem exists_negative_Spencer_ABC_linear_bound {d : ℕ}
    (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z r (r + 4)
        (OrderedSpencerFullCoefficients.negativeCurvatureWords r) V) ∧
      mass E ≤ 8 * ((r + 2 : ℕ) : ℝ) := by
  obtain ⟨E, he, hm⟩ := exists_negative_Spencer_ABC z r
  exact ⟨E, he, hm.trans (negative_native_mass r)⟩

end ProjectiveTwistorEinsteinGerms.NormalizedKCoefficientMass
end
