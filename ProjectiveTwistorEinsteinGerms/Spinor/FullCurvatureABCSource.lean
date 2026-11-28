module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullCurvatureInput
public import ProjectiveTwistorEinsteinGerms.Spinor.WeylABCFamily
public import ProjectiveTwistorEinsteinGerms.Spinor.ScalarLambdaSourceCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullCurvatureABCSource

open FixedTangent Spinor MvPolynomial BiTensorDiagonal TensorAverageAdjoint
open AveragedTensorDiagonal BiPrefixAssembly TwoSpinSlotAction TwoSpinPolynomialAction
open WeylFreeIndexSource CurvatureEpsilonFormula ScalarCurvaturePrefix
open ABCAtomicMass FullCurvatureInput
open scoped BigOperators

/-- A concrete sum of the ORIGINAL three finite ABC coefficient
representations, on their original independent ordered two-input types.
No coefficient or source witness is supplied as an extra structure field. -/
def source (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) : Index → MixedInput ℂ (n + 1) (m + 1) :=
  assemble (WeylABCFamily.plus n m) (WeylResidualTensor.inputs 4 0 n m V T) +
    assemble (WeylABCFamily.minus n m) (WeylResidualTensor.inputs 0 4 n m W T) +
    assemble (ScalarLambdaABCMass.curvature_payload n m) (ScalarTwoInputAtom.inputs n m Λ T)

/-- Exactly the sum of the three ORIGINAL weighted infimum masses;
this is a finite representation cost, not a new norm instance. -/
def representationCost (n m : ℕ) : ℝ :=
  mass (WeylABCFamily.plus n m) + mass (WeylABCFamily.minus n m) +
    mass (ScalarLambdaABCMass.curvature_payload n m)

def scaledCost (n m : ℕ) : ℝ :=
  mass (ABCSpencerMass.scale (WeylABCFamily.plus n m)) +
    mass (ABCSpencerMass.scale (WeylABCFamily.minus n m)) +
    mass (ABCSpencerMass.scale (ScalarLambdaABCMass.curvature_payload n m))

private theorem inputs_zero (N M n m : ℕ) (V : MixedInput ℂ N M) (T : MixedInput ℂ n m) :
    WeylResidualTensor.inputs N M n m V T 0 = V := rfl

private theorem inputs_one (N M n m : ℕ) (V : MixedInput ℂ N M) (T : MixedInput ℂ n m) :
    WeylResidualTensor.inputs N M n m V T 1 = T := rfl

private theorem plus_family (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ n m) :
    assemble (WeylABCFamily.plus n m) (WeylResidualTensor.inputs 4 0 n m V T) =
      ActualWeylPrefix.plusInput (plusZeroLinearEquiv ℂ V) n m T := by
  simpa only [inputs_zero, inputs_one] using
    WeylABCFamily.plus_source n m (WeylResidualTensor.inputs 4 0 n m V T)

private theorem minus_family (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n m) :
    assemble (WeylABCFamily.minus n m) (WeylResidualTensor.inputs 0 4 n m V T) =
      ActualWeylPrefix.minusInput (minusZeroLinearEquiv ℂ V) n m T := by
  simpa only [inputs_zero, inputs_one] using
    WeylABCFamily.minus_source n m (WeylResidualTensor.inputs 0 4 n m V T)

private theorem prefix_add (F G : Index → Index → BiPoly) (a : Index) :
    prefixTau (fun b c => F b c + G b c) a = prefixTau F a + prefixTau G a := by
  simp only [prefixTau, mul_add, Finset.sum_add_distrib]

/-- Exact full original curvature source, including independent Lambda,
on arbitrary complete target tensors and all ranks including0/1. -/
theorem source_joint (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (source n m V W Λ T a) =
      prefixTau (fun b c =>
        leftPolynomialAction (plusWeyl (plusZeroLinearEquiv ℂ V) b c + Λ • plusScalar b c)
          (jointDiagonal n m T) +
        rightPolynomialAction (minusWeyl (minusZeroLinearEquiv ℂ W) b c + Λ • minusScalar b c)
          (jointDiagonal n m T)) a := by
  simp only [source, Pi.add_apply, joint_add]
  rw [plus_family, minus_family, ActualWeylPrefix.joint_plusInput, ActualWeylPrefix.joint_minusInput,
    ScalarLambdaSourceCoefficient.prefix_coefficient]
  rw [← prefixTau_plusWeyl (plusZeroLinearEquiv ℂ V) (jointDiagonal n m T) a,
    ← prefixTau_minusWeyl (minusZeroLinearEquiv ℂ W) (jointDiagonal n m T) a]
  have hshift := prefix_scalar_shift_actual
    (fun b c => plusWeyl (plusZeroLinearEquiv ℂ V) b c)
    (fun b c => minusWeyl (minusZeroLinearEquiv ℂ W) b c) Λ n m T a
  have hs := prefix_scalar_scaled_actual Λ n m T a
  rw [← hs] at hshift
  have hb : prefixTau (fun b c =>
      leftPolynomialAction (plusWeyl (plusZeroLinearEquiv ℂ V) b c) (jointDiagonal n m T) +
      rightPolynomialAction (minusWeyl (minusZeroLinearEquiv ℂ W) b c) (jointDiagonal n m T)) a =
      prefixTau (fun b c => leftPolynomialAction (plusWeyl (plusZeroLinearEquiv ℂ V) b c)
        (jointDiagonal n m T)) a +
      prefixTau (fun b c => rightPolynomialAction (minusWeyl (minusZeroLinearEquiv ℂ W) b c)
        (jointDiagonal n m T)) a := prefix_add _ _ a
  rw [hb] at hshift
  exact ((sub_eq_iff_eq_add.mp hshift).trans (add_comm _ _)).symm

/-- The finite coefficient representation equals the actual all-slot
full-curvature/prefix tensor family, not only a polynomial proxy. -/
theorem source_eq_fullInput (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) : source n m V W Λ T = fullInput n m V W Λ T := by
  funext a
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [source_joint, joint_fullInput]

theorem representationCost_nonneg (n m : ℕ) : 0 ≤ representationCost n m :=
  add_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _)

theorem representationCost_bound (n m : ℕ) :
    representationCost n m ≤ (19 / 6 : ℝ) * ((n + m : ℕ) : ℝ) := by
  have hp := WeylABCFamily.plus_mass n m
  have hm := WeylABCFamily.minus_mass n m
  have hs := ScalarLambdaABCMass.mass_curvature n m
  unfold representationCost
  push_cast at hs ⊢
  linarith

/-- SAME three original coefficient scales and SAME original masses.
The physical degree-product gate is retained. -/
theorem scaledCost_bound (n m : ℕ) (hprod : 5 ≤ (n + 1) * (m + 1)) :
    scaledCost n m ≤ (95 / 24 : ℝ) * ((n + m : ℕ) : ℝ) := by
  have hp := WeylABCFamily.plus_scaled_mass n m hprod
  have hm := WeylABCFamily.minus_scaled_mass n m hprod
  have hs := ScalarLambdaABCMass.scaled_mass_curvature n m hprod
  unfold scaledCost
  push_cast at hs ⊢
  linarith

theorem native_bound (r n m : ℕ) (hsum : n + m = 2 * r + 2)
    (hprod : 5 ≤ (n + 1) * (m + 1)) :
    scaledCost n m ≤ 8 * ((r + 1 : ℕ) : ℝ) := by
  have h := scaledCost_bound n m hprod
  rw [hsum] at h
  push_cast at h ⊢
  linarith

/-- Actual native outer W_(r-1) degrees; low target degree0 at r=1
is covered by the full coefficient construction. Typed original K-word
and Jstar/MInput application remain separate connection gates. -/
theorem positive_bound (r : ℕ) (hr : 1 ≤ r) :
    scaledCost (r + 3) (r - 1) ≤ 8 * ((r + 1 : ℕ) : ℝ) := by
  apply native_bound r (r + 3) (r - 1) (by omega)
  have h : r - 1 + 1 = r := by omega
  rw [h]
  nlinarith [Nat.mul_le_mul hr hr]

theorem negative_bound (r : ℕ) (hr : 1 ≤ r) :
    scaledCost (r - 1) (r + 3) ≤ 8 * ((r + 1 : ℕ) : ℝ) := by
  apply native_bound r (r - 1) (r + 3) (by omega)
  have h : r - 1 + 1 = r := by omega
  rw [h]
  nlinarith [Nat.mul_le_mul hr hr]

end ProjectiveTwistorEinsteinGerms.FullCurvatureABCSource
end
