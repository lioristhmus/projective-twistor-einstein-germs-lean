module

public import ProjectiveTwistorEinsteinGerms.Curvature.HighestReconstruction

/-!
# Linear identification of the actual homogeneous compatibility kernel

The target carrier is the original homogeneous tensor equations. Membership is
not defined as merely belonging to the image of free inputs. Reconstruction
proves the two sets coincide and provides the inverse of the linear map.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestCurvature

open FixedTangent Spinor

theorem ofInputs_add {r : ℕ} (U U' : FreePlus ℂ r) (V V' : FreeMinus ℂ r) :
    ofInputs (U + U') (V + V') = ofInputs U V + ofInputs U' V' := by
  funext v a b c d
  simp only [Pi.add_apply, ofInputs]
  simp only [jetOfArrays_apply]
  simp only [value, HighestSpinor.ofNegative, HighestSpinor.ofInput, map_add]
  ring

theorem ofInputs_smul {r : ℕ} (c : ℂ) (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    ofInputs (c • U) (c • V) = c • ofInputs U V := by
  funext v a b d e
  simp only [Pi.smul_apply, ofInputs]
  simp only [jetOfArrays_apply]
  simp only [value, HighestSpinor.ofNegative, HighestSpinor.ofInput, map_smul, smul_eq_mul]
  ring

theorem ofInputs_zero (r : ℕ) :
    ofInputs (0 : FreePlus ℂ r) (0 : FreeMinus ℂ r) = 0 := by
  simpa only [zero_smul] using
    ofInputs_smul (r := r) 0 (0 : FreePlus ℂ r) (0 : FreeMinus ℂ r)

def compatibleSubmodule (r : ℕ) : Submodule ℂ (Jet r) where
  carrier := {J | Compatible J}
  zero_mem' := by
    change Compatible (0 : Jet r)
    rw [← ofInputs_zero r]
    exact ofInputs_compatible _ _
  add_mem' := by
    intro J K hJ hK
    change Compatible (J + K)
    rw [← ofInputs_readouts hJ, ← ofInputs_readouts hK, ← ofInputs_add]
    exact ofInputs_compatible _ _
  smul_mem' := by
    intro c J hJ
    change Compatible (c • J)
    rw [← ofInputs_readouts hJ, ← ofInputs_smul]
    exact ofInputs_compatible _ _

def inputToKernel (r : ℕ) :
    (FreePlus ℂ r × FreeMinus ℂ r) →ₗ[ℂ] compatibleSubmodule r where
  toFun U := ⟨ofInputs U.1 U.2, ofInputs_compatible U.1 U.2⟩
  map_add' U V := Subtype.ext (ofInputs_add U.1 V.1 U.2 V.2)
  map_smul' c U := Subtype.ext (ofInputs_smul c U.1 U.2)

theorem inputToKernel_bijective (r : ℕ) : Function.Bijective (inputToKernel r) := by
  constructor
  · intro U V h
    have hp := congrArg (fun J : compatibleSubmodule r => plusInput J.val) h
    have hm := congrArg (fun J : compatibleSubmodule r => minusInput J.val) h
    change plusInput (ofInputs U.1 U.2) = plusInput (ofInputs V.1 V.2) at hp
    change minusInput (ofInputs U.1 U.2) = minusInput (ofInputs V.1 V.2) at hm
    rw [plusInput_ofInputs, plusInput_ofInputs] at hp
    rw [minusInput_ofInputs, minusInput_ofInputs] at hm
    exact Prod.ext hp hm
  · intro J
    refine ⟨(plusInput J.val, minusInput J.val), ?_⟩
    apply Subtype.ext
    exact ofInputs_readouts J.property

def kernelLinearEquiv (r : ℕ) :
    (FreePlus ℂ r × FreeMinus ℂ r) ≃ₗ[ℂ] compatibleSubmodule r :=
  LinearEquiv.ofBijective (inputToKernel r) (inputToKernel_bijective r)

theorem kernelLinearEquiv_apply (r : ℕ) (U : FreePlus ℂ r × FreeMinus ℂ r) :
    (kernelLinearEquiv r U).val = ofInputs U.1 U.2 := rfl

theorem kernelLinearEquiv_symm_apply (r : ℕ) (J : compatibleSubmodule r) :
    (kernelLinearEquiv r).symm J = (plusInput J.val, minusInput J.val) := by
  apply (kernelLinearEquiv r).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (ofInputs_readouts J.property).symm

end ProjectiveTwistorEinsteinGerms.HighestCurvature
