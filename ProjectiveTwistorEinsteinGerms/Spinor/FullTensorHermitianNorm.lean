module

public import ProjectiveTwistorEinsteinGerms.Spinor.MixedRecords
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullTensorHermitianNorm

open FixedTangent Spinor
open scoped BigOperators

/-- All ordered basis slots of the original two symmetric covariant factors.
Repeated count components are retained, with their full multiplicities. -/
abbrev FullIndex (n m : ℕ) := (Fin n → SpinIndex) × (Fin m → SpinIndex)

def coordinates (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] (FullIndex n m → ℂ) :=
  LinearMap.pi fun s => mixedComponent ℂ n m (onesCount s.1) (onesCount s.2)

/-- The actual full-tensor Hermitian readout with orthonormal alternating
spin bases. WithLp 2 is explicit; no global norm instance is changed. -/
def fullTensor (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] EuclideanSpace ℂ (FullIndex n m) :=
  (WithLp.linearEquiv 2 ℂ (FullIndex n m → ℂ)).symm.toLinearMap.comp (coordinates n m)

theorem fullTensor_apply (n m : ℕ) (U : MixedInput ℂ n m) (s : FullIndex n m) :
    fullTensor n m U s = mixedComponent ℂ n m (onesCount s.1) (onesCount s.2) U := rfl

theorem fullTensor_injective (n m : ℕ) : Function.Injective (fullTensor n m) := by
  intro U V h
  apply (mixedRecordLinearEquiv ℂ n m).injective
  funext s
  rcases s with ⟨a, b⟩
  rw [mixedRecordLinearEquiv_apply, mixedRecordLinearEquiv_apply]
  have hs := congrArg
    (fun T : EuclideanSpace ℂ (FullIndex n m) => T (canonicalSlots a, canonicalSlots b)) h
  simpa only [fullTensor_apply, onesCount_canonicalSlots] using hs

def fullNorm (n m : ℕ) (U : MixedInput ℂ n m) : ℝ := ‖fullTensor n m U‖

theorem fullNorm_nonneg (n m : ℕ) (U : MixedInput ℂ n m) : 0 ≤ fullNorm n m U :=
  norm_nonneg _

theorem fullNorm_sq_eq (n m : ℕ) (U : MixedInput ℂ n m) :
    fullNorm n m U ^ 2 = ∑ s : FullIndex n m,
      ‖mixedComponent ℂ n m (onesCount s.1) (onesCount s.2) U‖ ^ 2 := by
  simpa only [fullNorm, fullTensor_apply] using EuclideanSpace.norm_sq_eq (fullTensor n m U)

theorem fullNorm_eq_zero_iff (n m : ℕ) (U : MixedInput ℂ n m) :
    fullNorm n m U = 0 ↔ U = 0 := by
  rw [fullNorm, norm_eq_zero, ← (fullTensor n m).map_zero]
  exact (fullTensor_injective n m).eq_iff

theorem fullNorm_add_le (n m : ℕ) (U V : MixedInput ℂ n m) :
    fullNorm n m (U + V) ≤ fullNorm n m U + fullNorm n m V := by
  simpa only [fullNorm, map_add] using norm_add_le (fullTensor n m U) (fullTensor n m V)

theorem fullNorm_smul (n m : ℕ) (c : ℂ) (U : MixedInput ℂ n m) :
    fullNorm n m (c • U) = ‖c‖ * fullNorm n m U := by
  simp only [fullNorm, map_smul, norm_smul]

theorem component_norm_le_fullNorm (n m : ℕ) (U : MixedInput ℂ n m)
    (a : Fin (n + 1)) (b : Fin (m + 1)) :
    ‖mixedComponent ℂ n m a b U‖ ≤ fullNorm n m U := by
  have h := PiLp.norm_apply_le (fullTensor n m U) (canonicalSlots a, canonicalSlots b)
  simpa only [fullTensor_apply, onesCount_canonicalSlots, fullNorm] using h

end ProjectiveTwistorEinsteinGerms.FullTensorHermitianNorm
end
