module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass
public import ProjectiveTwistorEinsteinGerms.Spinor.SpecifiedComposedInputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CommonInsertedInputs

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor
open FixedValenceDiagram FixedValenceAtomicMass DiagramBlockEmbedding
open OuterPairRepresentationCore SpecifiedComposedInputs

/-- Input equality transport, retaining the same full tensor at each
original occurrence. No rank normalization or new input is introduced. -/
def castInputs {a : ℕ} {P Q R S : Fin a → ℕ} (hP : P = R) (hQ : Q = S)
    (U : ∀ i, MixedInput ℂ (P i) (Q i)) : ∀ i, MixedInput ℂ (R i) (S i) := fun i =>
  castTensor (congrFun hP i) (congrFun hQ i) (U i)

theorem castInputs_surjective {a : ℕ} {P Q R S : Fin a → ℕ} (hP : P = R) (hQ : Q = S) :
    Function.Surjective (castInputs hP hQ) := by
  cases hP
  cases hQ
  intro U
  exact ⟨U, rfl⟩

/-- Removing the SAME original position erases its degree change. -/
theorem degrees_update {a b : ℕ} (P : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K : ℕ) (p : Fin b → ℕ) :
    degrees (fun i => Function.update P v K (v.succAbove i)) p =
      degrees (fun i => P (v.succAbove i)) p := by
  congr 1
  funext i
  exact Function.update_of_ne (Fin.succAbove_ne v i) K P

def toCommon {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) : Inputs P Q v p q :=
  castInputs (degrees_update P v K p) (degrees_update Q v L q) U

theorem toCommon_surjective {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ) : Function.Surjective (toCommon P Q v K L p q) :=
  castInputs_surjective (degrees_update P v K p) (degrees_update Q v L q)

theorem oldExternal_toCommon {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    oldExternal P Q v K L p q U =
      externalInputs (fun i => P (v.succAbove i)) (fun i => Q (v.succAbove i)) p q
        (toCommon P Q v K L p q U) := by
  funext i
  apply joint_diagonal_injective _ _
  simp only [oldExternal, externalInputs, toCommon, castInputs, joint_castTensor]

theorem innerInputs_toCommon {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    innerInputs (fun i => P (v.succAbove i)) (fun i => Q (v.succAbove i)) p q
        (toCommon P Q v K L p q U) =
      innerInputs (fun i => Function.update P v K (v.succAbove i))
        (fun i => Function.update Q v L (v.succAbove i)) p q U := by
  funext i
  apply joint_diagonal_injective _ _
  simp only [innerInputs, toCommon, castInputs, joint_castTensor]

/-- Equality transport of the ORIGINAL coefficient spaces preserves
the actual assemble on all inputs and the SAME weighted infimum mass. -/
theorem exists_cast_ABC {a : ℕ} {P Q R S : Fin a → ℕ} {n m : ℕ}
    (hP : P = R) (hQ : Q = S) (D : ABCAtomicMass.Blocks P Q n m) :
    ∃ E : ABCAtomicMass.Blocks R S n m,
      (∀ U, ABCAtomicMass.assemble E (castInputs hP hQ U) = ABCAtomicMass.assemble D U) ∧
      ABCAtomicMass.mass E = ABCAtomicMass.mass D := by
  cases hP
  cases hQ
  exact ⟨D, fun _ => rfl, rfl⟩

/-- Every constructed local coefficient reaches the SAME original
external/inner signature with scalar ONE. Surjectivity above ensures
that this readback covers every common full input. -/
theorem exists_common_ABC {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ) {n m : ℕ}
    (D : ABCAtomicMass.Blocks
      (degrees (fun i => Function.update P v K (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v L (v.succAbove i)) q) n m) :
    ∃ E : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U, ABCAtomicMass.assemble E (toCommon P Q v K L p q U) = ABCAtomicMass.assemble D U) ∧
      ABCAtomicMass.mass E = ABCAtomicMass.mass D :=
  exists_cast_ABC (degrees_update P v K p) (degrees_update Q v L q) D

end ProjectiveTwistorEinsteinGerms.CommonInsertedInputs
end
