module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalSpencerDoubleReadout
public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinProjectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Spinor.BiPrefixAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualJstarPolynomial

open FixedTangent Spinor MvPolynomial FullTensorHermitianNorm
open NestedFreeProjection ActualPrefixFreeProjection TwoSpinProjectionAlgebra TwoSpinExchangeCompression
open ActualSpencerFullTensor ActualSpencerCompression ActualSpencerAdjoint
open OriginalUpperRowsTensorBridge
open TensorSlotDiagonal BiTensorDiagonal AveragedTensorDiagonal
open BiPrefixAssembly
open scoped BigOperators

def rawPrefix (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) (a : Index) :
    TensorArray (n + 1) (m + 1) :=
  prefixArray n m (fun c d => tensorArray n m (F a (c, d)))

theorem transport_original_rawPrefix (n m : ℕ)
    (F : Index → Index → MixedInput ℂ n m) (a : Index) :
    transport (derivativeConsEquiv n).symm (derivativeConsEquiv m).symm
      (originalArray n m (F a)) = rawPrefix n m F a := by
  funext s t
  rfl

/-- The ACTUAL original J* is the same factorial mean of the literal
regrouped tensor. No range or pure-tensor assumption is introduced. -/
theorem JAdjoint_double_average (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    JAdjointInput n m (doubleReadout n m F) =
      fun a => averagedTensor (n + 1) (m + 1) (rawPrefix n m F a) := by
  apply outerReadout_injective (n + 1) (m + 1)
  unfold JAdjointInput
  rw [blockInput_readout, blockMean_double]
  ext x
  change average (transport (derivativeConsEquiv n).symm (derivativeConsEquiv m).symm
      (originalArray n m (F x.1))) x.2.1 x.2.2 =
    tensorArray (n + 1) (m + 1) (averagedTensor (n + 1) (m + 1) (rawPrefix n m F x.1))
      x.2.1 x.2.2
  rw [transport_original_rawPrefix]
  exact (averagedTensor_components (n + 1) (m + 1) (rawPrefix n m F x.1) x.2.1 x.2.2).symm

theorem joint_JAdjoint_double (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (JAdjointInput n m (doubleReadout n m F) a) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * jointDiagonal n m (F a (c, d)) := by
  rw [JAdjoint_double_average, joint_averagedTensor]
  simp only [rawPrefix, arrayDiagonal_prefix, arrayDiagonal_actual]

theorem tau_doubleReadout (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    tau n m (doubleReadout n m F) = doubleReadout n m (fun a b => F b a) := by
  ext x
  rfl

/-- Exact B.3 slot map of the ACTUAL J* tau: multiply by one variable
in each original spin factor and sum the free derivative index, coefficient ONE. -/
theorem joint_JAdjoint_tau (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (JAdjointInput n m (tau n m (doubleReadout n m F)) a) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * jointDiagonal n m (F (c, d) a) := by
  rw [tau_doubleReadout]
  exact joint_JAdjoint_double n m (fun b a => F a b) a

end ProjectiveTwistorEinsteinGerms.ActualJstarPolynomial
end
