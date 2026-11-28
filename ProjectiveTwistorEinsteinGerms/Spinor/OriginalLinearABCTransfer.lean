module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalFullTensorTransferReconstruction
public import ProjectiveTwistorEinsteinGerms.Spinor.SameInputTwoSpinSlotTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCSpencerMass
public import ProjectiveTwistorEinsteinGerms.Curvature.MInputABCImageAction
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedLinearBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLinearABCTransfer

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open ABCAtomicMass ActualABCAssembly SameInputTwoSpinSlotTransfer
open BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open TensorAverageAdjoint ActualChosenFactorTransfer DoubleLowerOutputProjection
open OriginalFullTensorTransferReconstruction ActualSpinSlotAlgebra
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge OriginalLeadingHermitianBound ActualJstarPolynomial
open scoped BigOperators

/-- The literal original leading source at the unchanged specified input.
Both new spin slots are tested against an arbitrary full higher tensor. -/
def linearSource {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (v : Fin a)
    (B : Blocks p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    Index → MixedInput ℂ (n + 2) (m + 2) :=
  JAdjointInput (n + 1) (m + 1) (tau (n + 1) (m + 1)
    (doubleReadout (n + 1) (m + 1)
      (fun cd => assemble B (Function.update U v (basisInsertion cd (p v) (q v) W)))))

private theorem contraction_commute (T : SpinIndex → SpinIndex → BiPoly) :
    contractRight (fun d => contractLeft (fun c => T c d)) =
      contractLeft (fun c => contractRight (fun d => T c d)) := by
  simp only [contractRight, contractLeft]
  ring

private theorem source_add (n m : ℕ) (F G : Index → Index → MixedInput ℂ n m) :
    JAdjointInput n m (tau n m (doubleReadout n m (F + G))) =
      JAdjointInput n m (tau n m (doubleReadout n m F)) +
        JAdjointInput n m (tau n m (doubleReadout n m G)) := by
  funext ab
  apply joint_diagonal_injective _ _
  simp only [Pi.add_apply]
  rw [joint_add, joint_JAdjoint_tau, joint_JAdjoint_tau, joint_JAdjoint_tau]
  simp only [Pi.add_apply, joint_add, mul_add, Finset.sum_add_distrib]

private theorem restoreC_add (n m : ℕ) (U V : MixedInput ℂ n m) :
    restoreC n m (U + V) = restoreC n m U + restoreC n m V := by
  funext ab
  change leftLowerLinear n (m + 1) ab.1 (rightLowerLinear n m ab.2 (U + V)) =
    leftLowerLinear n (m + 1) ab.1 (rightLowerLinear n m ab.2 U) +
      leftLowerLinear n (m + 1) ab.1 (rightLowerLinear n m ab.2 V)
  rw [map_add, map_add]

set_option maxHeartbeats 400000 in
/-- Construct all three original raw ABC coefficients for the ACTUAL
leading source. The component bounds retain each exact inverse degree;
no reconstruction or mass witness is a premise. -/
theorem raw_transfer_exists {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (v : Fin a) (B : Blocks p q n m) :
    ∃ E : Blocks (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n + 1) (m + 1),
      (∀ U W, assemble E (replaceBothInputs p q U v W) = linearSource v B U W) ∧
      atomicMass E.1 ≤ atomicMass B.1 ∧
      atomicMass E.2.1 ≤ atomicMass B.2.1 ∧
      atomicMass E.2.2 ≤ (1 / ((m + 3 : ℕ) : ℝ)) * atomicMass B.1 +
        (1 / ((n + 3 : ℕ) : ℝ)) * atomicMass B.2.1 + atomicMass B.2.2 := by
  obtain ⟨AS, hAS, hmAS⟩ := shift_both_exists v B.1
  obtain ⟨BS, hBS, hmBS⟩ := shift_both_exists v B.2.1
  obtain ⟨CS, hCS, hmCS⟩ := shift_both_exists v B.2.2
  obtain ⟨AC0, hAC, hmAC⟩ := shift_left_leak_right_exists v (by omega : 0 < m + 2) B.1
  obtain ⟨BC0, hBC, hmBC⟩ := shift_right_leak_left_exists v (by omega : 0 < n + 2) B.2.1
  let AC : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
      (n + 1) (m + 1) := AC0
  let BC : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
      (n + 1) (m + 1) := BC0
  refine ⟨(AS, BS, AC + BC + CS), ?_, hmAS, hmBS, ?_⟩
  · intro U W
    let TA := fun c d => B.1.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W))
    let TB := fun c d => B.2.1.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W))
    let TC := fun c d => B.2.2.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W))
    let V := replaceBothInputs p q U v W
    have eAS : AS.val V = contractTensorRight (n + 1) (m + 2)
        (fun d => contractTensorLeft n (m + 2) (fun c => TA c d)) := by
      apply joint_diagonal_injective _ _
      rw [contractTensorRight_joint]
      simp_rw [contractTensorLeft_joint]
      exact hAS U W
    have eBS : BS.val V = contractTensorLeft (n + 2) (m + 1)
        (fun c => contractTensorRight (n + 2) m (TB c)) := by
      apply joint_diagonal_injective _ _
      rw [contractTensorLeft_joint]
      simp_rw [contractTensorRight_joint]
      exact (hBS U W).trans (contraction_commute _)
    have eCS : CS.val V = contractTensorLeft n (m + 1)
        (fun c => contractTensorRight n m (TC c)) := by
      apply joint_diagonal_injective _ _
      rw [contractTensorLeft_joint]
      simp_rw [contractTensorRight_joint]
      exact (hCS U W).trans (contraction_commute _)
    have eAC : AC.val V = stripTensorRight (n + 1) (m + 1)
        (transferTensorRight (n + 1) (m + 1)
          (fun d => contractTensorLeft n (m + 2) (fun c => TA c d))) := by
      apply joint_diagonal_injective _ _
      rw [strip_transfer_right_joint]
      simp_rw [contractTensorLeft_joint]
      exact hAC U W
    have eBC : BC.val V = stripTensorLeft (n + 1) (m + 1)
        (transferTensorLeft (n + 1) (m + 1)
          (fun c => contractTensorRight (n + 2) m (TB c))) := by
      apply joint_diagonal_injective _ _
      rw [strip_transfer_left_joint]
      simp_rw [contractTensorRight_joint]
      exact hBC U W
    have ha := (restoreA_decomposition n m TA).trans
      (congrArg₂ (fun X Y => restoreA (n + 1) (m + 1) X +
        restoreC (n + 1) (m + 1) Y) eAS.symm eAC.symm)
    have hb := (restoreB_decomposition n m TB).trans
      (congrArg₂ (fun X Y => restoreB (n + 1) (m + 1) X +
        restoreC (n + 1) (m + 1) Y) eBS.symm eBC.symm)
    have hc := (restoreC_decomposition n m TC).trans
      (congrArg (restoreC (n + 1) (m + 1)) eCS.symm)
    change restoreA (n + 1) (m + 1) (AS.val V) +
      restoreB (n + 1) (m + 1) (BS.val V) +
      restoreC (n + 1) (m + 1) (AC.val V + BC.val V + CS.val V) =
        JAdjointInput (n + 1) (m + 1) (tau (n + 1) (m + 1)
          (doubleReadout (n + 1) (m + 1)
            ((fun cd : Index => restoreA n m (TA cd.1 cd.2)) +
              (fun cd : Index => restoreB n m (TB cd.1 cd.2)) +
              (fun cd : Index => restoreC n m (TC cd.1 cd.2)))))
    rw [source_add, source_add, ha, hb, hc, restoreC_add, restoreC_add]
    abel
  · exact (atomicMass_add_le (AC + BC) CS).trans
      (add_le_add ((atomicMass_add_le AC BC).trans (add_le_add hmAC hmBC)) hmCS)

private theorem norm_upper_ratio (N : ℕ) :
    ‖(N : ℂ) / ((N : ℂ) + 1)‖ = (N : ℝ) / ((N : ℝ) + 1) := by
  have he : (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) := by simp only [Nat.cast_add, Nat.cast_one]
  rw [he, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem norm_spencer_factor (N M : ℕ) (h : (1 : ℝ) < (N : ℝ) * M) :
    ‖(N : ℂ) * (M : ℂ) / ((N : ℂ) * (M : ℂ) - 1)‖ =
      OrderedLinearBudget.spencerFactor N M := by
  have he : (N : ℂ) * (M : ℂ) / ((N : ℂ) * (M : ℂ) - 1) =
      (OrderedLinearBudget.spencerFactor N M : ℂ) := by
    simp only [OrderedLinearBudget.spencerFactor, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one]
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (OrderedLinearBudget.spencerFactor_pos _ _ h)]

/-- The exact paper matrix is a bound for the SAME original atomic
mass after the ACTUAL M scaling, rather than a scalar proxy alone. -/
theorem scaled_mass_matrix {a b : ℕ} {p q : Fin a → ℕ} {P Q : Fin b → ℕ} {n m : ℕ}
    (B : Blocks p q n m)
    (E : Blocks P Q (n + 1) (m + 1))
    (hA : atomicMass E.1 ≤ atomicMass B.1)
    (hB : atomicMass E.2.1 ≤ atomicMass B.2.1)
    (hC : atomicMass E.2.2 ≤ (1 / ((m + 3 : ℕ) : ℝ)) * atomicMass B.1 +
      (1 / ((n + 3 : ℕ) : ℝ)) * atomicMass B.2.1 + atomicMass B.2.2) :
    mass (ABCSpencerMass.scale E) ≤ OrderedLinearBudget.transferredMass
      (n + 2) (m + 2) (atomicMass B.1) (atomicMass B.2.1) (atomicMass B.2.2) := by
  have hp : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m)]
  have hP := OrderedLinearBudget.spencerFactor_pos _ _ hp
  rw [ABCSpencerMass.mass_scale, norm_upper_ratio, norm_upper_ratio, norm_spencer_factor _ _ hp]
  have ha := mul_le_mul_of_nonneg_left hA
    (show (0 : ℝ) ≤ 2 * (((n + 2 : ℕ) : ℝ) / (((n + 2 : ℕ) : ℝ) + 1)) by positivity)
  have hb := mul_le_mul_of_nonneg_left hB
    (show (0 : ℝ) ≤ 2 * (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1)) by positivity)
  have hc := mul_le_mul_of_nonneg_left hC hP.le
  apply (add_le_add (add_le_add ha hb) hc).trans_eq
  simp only [OrderedLinearBudget.transferredMass, OrderedLinearBudget.weightedMass,
    Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  ring

/-- Original M Jstar tau of the actual leading source is represented
by the original ABC spans and satisfies the exact component matrix bound. -/
theorem exists_actual_linear_transfer {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (v : Fin a) (B : Blocks p q n m) :
    ∃ E : Blocks (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n + 1) (m + 1),
      (∀ U W, assemble E (replaceBothInputs p q U v W) =
        MInput (n + 1) (m + 1) (linearSource v B U W)) ∧
      mass E ≤ OrderedLinearBudget.transferredMass
        (n + 2) (m + 2) (atomicMass B.1) (atomicMass B.2.1) (atomicMass B.2.2) := by
  obtain ⟨D, hD, hA, hB, hC⟩ := raw_transfer_exists v B
  refine ⟨ABCSpencerMass.scale D, ?_, scaled_mass_matrix B D hA hB hC⟩
  intro U W
  have he := MInputABCImageAction.MInput_ABC_scaling (n + 1) (m + 1)
    (D.1.val (replaceBothInputs p q U v W))
    (D.2.1.val (replaceBothInputs p q U v W))
    (D.2.2.val (replaceBothInputs p q U v W))
  have hs := ABCSpencerMass.assemble_scale D (replaceBothInputs p q U v W)
  exact (he.trans hs.symm).symm.trans (congrArg (MInput (n + 1) (m + 1)) (hD U W))

/-- Actual positive native transfer, r>=2. The separate r=1 branch
has zero outer Q0 and is retained in the original recursion. -/
theorem positive_native_transfer {a : ℕ} {p q : Fin a → ℕ}
    (v : Fin a) (r : ℕ) (hr : 2 ≤ r) (B : Blocks p q (r + 2) (r - 2)) :
    ∃ E : Blocks (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (r + 2 + 1) (r - 2 + 1),
      (∀ U W, assemble E (replaceBothInputs p q U v W) =
        MInput (r + 2 + 1) (r - 2 + 1) (linearSource v B U W)) ∧
      mass E ≤ OrderedLinearBudget.c r * mass B := by
  obtain ⟨E, hE, hm⟩ := exists_actual_linear_transfer v B
  refine ⟨E, hE, hm.trans ?_⟩
  have hlow : r - 2 + 2 = r := by omega
  have elow : ((r - 2 : ℕ) : ℝ) + 2 = (r : ℝ) := by exact_mod_cast hlow
  have ehigh : ((r + 2 : ℕ) : ℝ) + 2 = (r : ℝ) + 4 := by push_cast; ring
  rw [elow, ehigh]
  exact OrderedLinearBudget.positive_chirality_transfer r (by omega) _ _ _
    (atomicMass_nonneg B.1) (atomicMass_nonneg B.2.1)

/-- Actual negative native transfer exchanges physical factors and the
first two block roles while keeping the SAME original weighted mass. -/
theorem negative_native_transfer {a : ℕ} {p q : Fin a → ℕ}
    (v : Fin a) (r : ℕ) (hr : 2 ≤ r) (B : Blocks p q (r - 2) (r + 2)) :
    ∃ E : Blocks (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (r - 2 + 1) (r + 2 + 1),
      (∀ U W, assemble E (replaceBothInputs p q U v W) =
        MInput (r - 2 + 1) (r + 2 + 1) (linearSource v B U W)) ∧
      mass E ≤ OrderedLinearBudget.c r * mass B := by
  obtain ⟨E, hE, hm⟩ := exists_actual_linear_transfer v B
  refine ⟨E, hE, hm.trans ?_⟩
  have hlow : r - 2 + 2 = r := by omega
  have elow : ((r - 2 : ℕ) : ℝ) + 2 = (r : ℝ) := by exact_mod_cast hlow
  have ehigh : ((r + 2 : ℕ) : ℝ) + 2 = (r : ℝ) + 4 := by push_cast; ring
  rw [elow, ehigh]
  exact OrderedLinearBudget.negative_chirality_transfer r (by omega) _ _ _
    (atomicMass_nonneg B.1) (atomicMass_nonneg B.2.1)

end ProjectiveTwistorEinsteinGerms.OriginalLinearABCTransfer
end
