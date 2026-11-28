module

public import ProjectiveTwistorEinsteinGerms.Paper.HighestKernel

/-!
# Actual independent zero/first-order free data give a finite completion

The original W0 inputs and numerical Lambda give the full zero-order Einstein
curvature; W1 gives its compatible first derivative. Only orders zero and one
are asserted. Higher storage is zero and no higher consistency or analytic
witness is assumed or concluded.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent Spinor HighestCurvature OrderZeroCurvature

def firstFamily (U0 : FreePlus ℂ 0) (V0 : FreeMinus ℂ 0)
    (U1 : FreePlus ℂ 1) (V1 : FreeMinus ℂ 1) (Λ : ℂ) : Family
  | 0 => tensor (fun _ => freeZeroCurvature U0 V0 Λ)
  | 1 => tensor (ofInputs U1 V1)
  | _ + 2 => 0

theorem firstFamily_zero_components (U0 : FreePlus ℂ 0) (V0 : FreeMinus ℂ 0)
    (U1 : FreePlus ℂ 1) (V1 : FreeMinus ℂ 1) (Λ : ℂ) (v : Fin 0 → Index) :
    components (firstFamily U0 V0 U1 V1 Λ 0) v = freeZeroCurvature U0 V0 Λ :=
  congrFun (components_tensor (fun _ : Fin 0 → Index => freeZeroCurvature U0 V0 Λ)) v

theorem firstFamily_nativeFinite (U0 : FreePlus ℂ 0) (V0 : FreeMinus ℂ 0)
    (U1 : FreePlus ℂ 1) (V1 : FreeMinus ℂ 1) (Λ : ℂ) :
    NativeFiniteCompletion 1 Λ (firstFamily U0 V0 U1 V1 Λ) := by
  have h0 : NativeAtOrder 0 Λ (firstFamily U0 V0 U1 V1 Λ) := by
    constructor
    · apply (nativeAlgebraic_iff _).mpr
      intro v
      rw [firstFamily_zero_components]
      exact IsAlgebraic.einstein _ _ Λ
    · apply (nativeRicci_iff _ Λ).mpr
      intro v b c
      rw [firstFamily_zero_components]
      simpa using ricci_freeZeroCurvature U0 V0 Λ b c
    · trivial
    · intro p s hr
      omega
  have hj := tensor_native (ofInputs_compatible U1 V1)
  have h1 : NativeAtOrder 1 Λ (firstFamily U0 V0 U1 V1 Λ) := by
    constructor
    · exact ⟨hj.first_swap, hj.last_swap, hj.pair_swap, hj.algebraic_bianchi⟩
    · exact hj.ricci_zero.trans (ricciTarget_succ 0 Λ).symm
    · exact nativeInnermost_of_native hj
    · intro p s hr
      omega
  intro r hr
  cases r with
  | zero => exact h0
  | succ r =>
    have he : r = 0 := by omega
    subst r
    exact h1

theorem firstFamily_zero_readouts (U0 : FreePlus ℂ 0) (V0 : FreeMinus ℂ 0)
    (U1 : FreePlus ℂ 1) (V1 : FreeMinus ℂ 1) (Λ : ℂ) (v : Fin 0 → Index)
    (a b c d : SpinIndex) :
    readPlus (weylPart Λ (components (firstFamily U0 V0 U1 V1 Λ 0) v)) a b c d =
      mixedComponent ℂ 4 0 (countIndex a b c d) 0 U0 ∧
    readMinus (weylPart Λ (components (firstFamily U0 V0 U1 V1 Λ 0) v)) a b c d =
      mixedComponent ℂ 0 4 0 (countIndex a b c d) V0 := by
  rw [firstFamily_zero_components]
  exact ⟨readPlus_freeZeroCurvature U0 V0 Λ a b c d,
    readMinus_freeZeroCurvature U0 V0 Λ a b c d⟩

theorem firstFamily_one_readout (U0 : FreePlus ℂ 0) (V0 : FreeMinus ℂ 0)
    (U1 : FreePlus ℂ 1) (V1 : FreeMinus ℂ 1) (Λ : ℂ) :
    Paper.averagedProjection (firstFamily U0 V0 U1 V1 Λ 1) = (U1, V1) := by
  change (plusInput (components (tensor (ofInputs U1 V1))),
    minusInput (components (tensor (ofInputs U1 V1)))) = (U1, V1)
  rw [components_tensor, plusInput_ofInputs, minusInput_ofInputs]

end ProjectiveTwistorEinsteinGerms.TensorCurvature
