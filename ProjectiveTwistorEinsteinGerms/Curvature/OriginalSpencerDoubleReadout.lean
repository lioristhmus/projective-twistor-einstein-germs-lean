module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerAdjoint
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualPrefixFreeProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge

open FixedTangent Spinor Equiv NestedFreeProjection ActualPrefixFreeProjection
open FullTensorHermitianNorm ActualSpencerFullTensor ActualSpencerCompression ActualSpencerAdjoint
open TwoSpinExchangeCompression
open scoped BigOperators

/-- All ordered components of the original two-outer-slot tensor. -/
def doubleReadout (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    EuclideanSpace ℂ (DoubleIndex n m) :=
  WithLp.toLp 2 (fun x => fullTensor n m (F x.1 x.2.1) x.2.2)

theorem regroup_double_apply (n m : ℕ) (F : Index → Index → MixedInput ℂ n m)
    (a : Index) (u : Fin (n + 1) → SpinIndex) (p : Fin (m + 1) → SpinIndex) :
    (regroupIsometry n m).symm (doubleReadout n m F) (a, (u, p)) =
      transport (derivativeConsEquiv n).symm (derivativeConsEquiv m).symm
        (originalArray n m (F a)) u p := by
  unfold regroupIsometry
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

theorem blockMean_double (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    blockMean (n + 1) (m + 1) ((regroupIsometry n m).symm (doubleReadout n m F)) =
      WithLp.toLp 2 (fun x : OuterIndex (n + 1) (m + 1) =>
        average (transport (derivativeConsEquiv n).symm (derivativeConsEquiv m).symm
          (originalArray n m (F x.1))) x.2.1 x.2.2) := by
  classical
  ext x
  simp only [blockMean, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  change ((Fintype.card (Perm (Fin (n + 1))) : ℂ) *
      (Fintype.card (Perm (Fin (m + 1))) : ℂ))⁻¹ *
      (∑ π : Perm (Fin (n + 1)), ∑ τ : Perm (Fin (m + 1)),
        (regroupIsometry n m).symm (doubleReadout n m F)
          (x.1, (x.2.1 ∘ π, x.2.2 ∘ τ))) = _
  simp only [regroup_double_apply]
  unfold NestedFreeProjection.average
  simp only [Fintype.card_perm]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro π _
  apply Finset.sum_congr (by ext; simp)
  intro τ _
  rfl

/-- The same fully upper mean, with the derivative slot included, is the
actual J* projection. The other outer slot is held fixed throughout. -/
theorem JAdjoint_double_zero (n m : ℕ) (F : Index → Index → MixedInput ℂ n m)
    (h : ∀ a, average (originalArray n m (F a)) = 0) :
    JAdjointInput n m (doubleReadout n m F) = 0 := by
  apply outerReadout_injective (n + 1) (m + 1)
  unfold JAdjointInput
  rw [blockInput_readout, blockMean_double]
  ext x
  change average (transport (derivativeConsEquiv n).symm (derivativeConsEquiv m).symm
      (originalArray n m (F x.1))) x.2.1 x.2.2 =
    mixedComponent ℂ (n + 1) (m + 1) (onesCount x.2.1) (onesCount x.2.2) 0
  rw [average_transport, h x.1, map_zero]
  rfl

end ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge
end
