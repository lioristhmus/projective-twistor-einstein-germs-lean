module

public import ProjectiveTwistorEinsteinGerms.Curvature.MInputABCImageAction
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualOutputABCDecomposition
public import ProjectiveTwistorEinsteinGerms.Curvature.RescaledAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalABCBlockRecovery

open FixedTangent Spinor HighestCurvature FiniteCurvature
open ActualSpencerSpectralComponents MInputABCImageAction ActualABCAssembly ABCAtomicMass
open ActualChosenFactorTransfer TensorUpperIsometry DoubleLowerOutputProjection
open RescaledAtomicMass
open scoped BigOperators

/-- Linearity of the ORIGINAL native projectors,proved through their
existing full-array readout. The original definition is unchanged. -/
theorem project_add (n m : ℕ) (l r : Bool)
    (D E : Index → MixedInput ℂ n m) :
    projectComponent n m l r (D + E) =
      projectComponent n m l r D + projectComponent n m l r E := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent,originalArray_add,map_add]

theorem project_smul (n m : ℕ) (l r : Bool) (c : ℂ)
    (D : Index → MixedInput ℂ n m) :
    projectComponent n m l r (c • D) = c • projectComponent n m l r D := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent,TwoSpinProjectionAlgebra.originalArray_smul,map_smul]

theorem project_zero (n m : ℕ) (l r : Bool) :
    projectComponent n m l r (0 : Index → MixedInput ℂ n m) = 0 := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent,originalArray_zero,map_zero]

theorem project_restoreA (n m : ℕ) (l r : Bool) (U : MixedInput ℂ n (m + 2)) :
    projectComponent (n + 1) (m + 1) l r (restoreA n m U) =
      if l = false ∧ r = true then restoreA n m U else 0 := by
  simpa only [A_image] using
    projectComponent_action (n + 1) (m + 1) l r false true (restoreA n m U)

theorem project_restoreB (n m : ℕ) (l r : Bool) (U : MixedInput ℂ (n + 2) m) :
    projectComponent (n + 1) (m + 1) l r (restoreB n m U) =
      if l = true ∧ r = false then restoreB n m U else 0 := by
  simpa only [B_image] using
    projectComponent_action (n + 1) (m + 1) l r true false (restoreB n m U)

theorem project_restoreC (n m : ℕ) (l r : Bool) (U : MixedInput ℂ n m) :
    projectComponent (n + 1) (m + 1) l r (restoreC n m U) =
      if l = false ∧ r = false then restoreC n m U else 0 := by
  simpa only [C_image] using
    projectComponent_action (n + 1) (m + 1) l r false false (restoreC n m U)

theorem project_sum_A (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    projectComponent (n + 1) (m + 1) false true
      (restoreA n m U + restoreB n m V + restoreC n m W) = restoreA n m U := by
  rw [project_add,project_add,project_restoreA,project_restoreB,project_restoreC]
  simp

theorem project_sum_B (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    projectComponent (n + 1) (m + 1) true false
      (restoreA n m U + restoreB n m V + restoreC n m W) = restoreB n m V := by
  rw [project_add,project_add,project_restoreA,project_restoreB,project_restoreC]
  simp

theorem project_sum_C (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    projectComponent (n + 1) (m + 1) false false
      (restoreA n m U + restoreB n m V + restoreC n m W) = restoreC n m W := by
  rw [project_add,project_add,project_restoreA,project_restoreB,project_restoreC]
  simp

/-- Original -+ projection,raw lower stripping in the unprimed factor,
then inverse upper inclusion in the primed factor. -/
def recoverA (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MixedInput ℂ n (m + 2) :=
  contractTensorRight n (m + 1) (fun b => stripTensorLeft n (m + 1)
    (fun a => projectComponent (n + 1) (m + 1) false true D (a,b)))

def recoverB (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MixedInput ℂ (n + 2) m :=
  contractTensorLeft (n + 1) m (fun a => stripTensorRight (n + 1) m
    (fun b => projectComponent (n + 1) (m + 1) true false D (a,b)))

def recoverC (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MixedInput ℂ n m :=
  stripTensorRight n m (fun b => stripTensorLeft n (m + 1)
    (fun a => projectComponent (n + 1) (m + 1) false false D (a,b)))

/-- Exact ORIGINAL stripped A block;no scalar correction or new inverse. -/
theorem recoverA_sum (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    recoverA n m (restoreA n m U + restoreB n m V + restoreC n m W) = U := by
  unfold recoverA
  rw [project_sum_A]
  have he : (fun b => stripTensorLeft n (m + 1)
      (fun a => restoreA n m U (a,b))) = rightUpper n (m + 1) U := by
    funext b
    exact OppositeOutputProjection.actual_strip_left_lower n (m + 1) (rightUpper n (m + 1) U b)
  rw [he]
  exact contractTensorRight_upper n (m + 1) U

theorem recoverB_sum (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    recoverB n m (restoreA n m U + restoreB n m V + restoreC n m W) = V := by
  unfold recoverB
  rw [project_sum_B]
  have he : (fun a => stripTensorRight (n + 1) m
      (fun b => restoreB n m V (a,b))) = leftUpper (n + 1) m V := by
    funext a
    exact OppositeOutputProjection.actual_strip_right_lower (n + 1) m (leftUpper (n + 1) m V a)
  rw [he]
  exact contractTensorLeft_upper (n + 1) m V

theorem recoverC_sum (n m : ℕ) (U : MixedInput ℂ n (m + 2))
    (V : MixedInput ℂ (n + 2) m) (W : MixedInput ℂ n m) :
    recoverC n m (restoreA n m U + restoreB n m V + restoreC n m W) = W := by
  unfold recoverC
  rw [project_sum_C]
  exact both_coefficients n m W

/-- Every independent full input recovers the SAME original diagram-span
coefficient block. Includes zero spin degrees and scalar input factors. -/
theorem recoverA_assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (V : ∀ i, MixedInput ℂ (p i) (q i)) :
    recoverA n m (assemble E V) = E.1.val V :=
  recoverA_sum n m (E.1.val V) (E.2.1.val V) (E.2.2.val V)

/-- Every independent full input recovers the SAME original diagram-span
coefficient block. Includes zero spin degrees and scalar input factors. -/
theorem recoverB_assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (V : ∀ i, MixedInput ℂ (p i) (q i)) :
    recoverB n m (assemble E V) = E.2.1.val V :=
  recoverB_sum n m (E.1.val V) (E.2.1.val V) (E.2.2.val V)

/-- Every independent full input recovers the SAME original diagram-span
coefficient block. Includes zero spin degrees and scalar input factors. -/
theorem recoverC_assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (V : ∀ i, MixedInput ℂ (p i) (q i)) :
    recoverC n m (assemble E V) = E.2.2.val V :=
  recoverC_sum n m (E.1.val V) (E.2.1.val V) (E.2.2.val V)

/-- Equality of the ACTUAL original assembled coefficients on ALL inputs
determines EACH original projected/stripped diagram-span map uniquely. -/
theorem blocks_unique {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E F : Blocks p q n m)
    (h : ∀ V, assemble E V = assemble F V) : E = F := by
  have hA : E.1 = F.1 := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro V
    exact (recoverA_assemble E V).symm.trans
      ((congrArg (recoverA n m) (h V)).trans (recoverA_assemble F V))
  have hB : E.2.1 = F.2.1 := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro V
    exact (recoverB_assemble E V).symm.trans
      ((congrArg (recoverB n m) (h V)).trans (recoverB_assemble F V))
  have hC : E.2.2 = F.2.2 := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro V
    exact (recoverC_assemble E V).symm.trans
      ((congrArg (recoverC n m) (h V)).trans (recoverC_assemble F V))
  exact Prod.ext hA (Prod.ext hB hC)

/-- Well-definedness of the SAME weighted infimum mass,without replacing
it by an infimum over arbitrary assembly witnesses. -/
theorem mass_eq_of_assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E F : Blocks p q n m)
    (h : ∀ V, assemble E V = assemble F V) : mass E = mass F :=
  congrArg mass (blocks_unique E F h)

theorem gamma_eq_of_assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (r : ℕ) (E F : Blocks p q n m) (h : ∀ V, assemble E V = assemble F V) :
    gamma r E = gamma r F := congrArg (gamma r) (blocks_unique E F h)

end ProjectiveTwistorEinsteinGerms.OriginalABCBlockRecovery
end

