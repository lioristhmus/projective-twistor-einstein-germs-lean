module

public import ProjectiveTwistorEinsteinGerms.Spinor.InputRelabelAtomicMass
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.InlineOccurrenceOrder

open FixedTangent Spinor FixedValenceDiagram FixedValenceAtomicMass DiagramInputRelabel
open DiagramBlockEmbedding

/-- Move the inner block to the original gap v. All equal factors remain
distinct indexed occurrences; external and inner relative order is unchanged. -/
def toInline {a b : ℕ} (v : Fin (a + 1)) (i : Fin (a + b)) : Fin (a + b) :=
  if hi : i.val < a then
    if hp : i.val < v.val then ⟨i.val, i.isLt⟩ else ⟨i.val + b, by omega⟩
  else ⟨v.val + (i.val - a), by omega⟩

def toBlocks {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b)) : Fin (a + b) :=
  if hp : j.val < v.val then ⟨j.val, j.isLt⟩
  else if hm : j.val < v.val + b then ⟨a + (j.val - v.val), by omega⟩
  else ⟨j.val - b, by omega⟩

theorem toInline_val {a b : ℕ} (v : Fin (a + 1)) (i : Fin (a + b)) :
    (toInline v i).val = if i.val < a then (if i.val < v.val then i.val else i.val + b)
      else v.val + (i.val - a) := by
  unfold toInline
  split_ifs <;> rfl

theorem toBlocks_val {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b)) :
    (toBlocks v j).val = if j.val < v.val then j.val
      else if j.val < v.val + b then a + (j.val - v.val) else j.val - b := by
  unfold toBlocks
  split_ifs <;> rfl

theorem blocks_inline {a b : ℕ} (v : Fin (a + 1)) (i : Fin (a + b)) :
    toBlocks v (toInline v i) = i := by
  apply Fin.ext
  simp only [toBlocks_val, toInline_val]
  split_ifs <;> omega

theorem inline_blocks {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b)) :
    toInline v (toBlocks v j) = j := by
  apply Fin.ext
  simp only [toInline_val, toBlocks_val]
  split_ifs <;> omega

def equiv {a b : ℕ} (v : Fin (a + 1)) : Fin (a + b) ≃ Fin (a + b) where
  toFun := toInline v
  invFun := toBlocks v
  left_inv := blocks_inline v
  right_inv := inline_blocks v

theorem external_position {a b : ℕ} (v : Fin (a + 1)) (i : Fin a) :
    ((equiv v) (Fin.castAdd b i)).val = if i.val < v.val then i.val else i.val + b := by
  change (toInline v (Fin.castAdd b i)).val = _
  rw [toInline_val]
  simp only [Fin.val_castAdd]
  split_ifs <;> omega

theorem inner_position {a b : ℕ} (v : Fin (a + 1)) (i : Fin b) :
    ((equiv v) (Fin.natAdd a i)).val = v.val + i.val := by
  change (toInline v (Fin.natAdd a i)).val = _
  rw [toInline_val]
  simp only [Fin.val_natAdd]
  split_ifs <;> omega

theorem prefix_inverse {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b)) (h : j.val < v.val) :
    (equiv v).symm j = Fin.castAdd b ⟨j.val, by omega⟩ := by
  apply Fin.ext
  simp [equiv, toBlocks, h]

theorem inner_inverse {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b))
    (h0 : v.val ≤ j.val) (h1 : j.val < v.val + b) :
    (equiv v).symm j = Fin.natAdd a ⟨j.val - v.val, by omega⟩ := by
  apply Fin.ext
  simp [equiv, toBlocks, not_lt.mpr h0, h1]

theorem suffix_inverse {a b : ℕ} (v : Fin (a + 1)) (j : Fin (a + b)) (h : v.val + b ≤ j.val) :
    (equiv v).symm j = Fin.castAdd b ⟨j.val - b, by omega⟩ := by
  apply Fin.ext
  have h0 : ¬ j.val < v.val := by omega
  simp [equiv, toBlocks, h0, not_lt.mpr h]

def inlineDegrees {a b : ℕ} (v : Fin (a + 1)) (s : Fin a → ℕ) (p : Fin b → ℕ) : Fin (a + b) → ℕ :=
  fun j => degrees s p ((equiv v).symm j)

theorem degree_external {a b : ℕ} (v : Fin (a + 1)) (s : Fin a → ℕ) (p : Fin b → ℕ) (i : Fin a) :
    inlineDegrees v s p ((equiv v) (Fin.castAdd b i)) = s i := by
  change degrees s p ((equiv v).symm ((equiv v) (Fin.castAdd b i))) = s i
  rw [Equiv.symm_apply_apply, degrees_external]

theorem degree_inner {a b : ℕ} (v : Fin (a + 1)) (s : Fin a → ℕ) (p : Fin b → ℕ) (i : Fin b) :
    inlineDegrees v s p ((equiv v) (Fin.natAdd a i)) = p i := by
  change degrees s p ((equiv v).symm ((equiv v) (Fin.natAdd a i))) = p i
  rw [Equiv.symm_apply_apply, degrees_inner]

/-- The actual coefficient in inline occurrence order exists, has exactly
the same ORIGINAL atomicMass, and evaluates identically on all full mixed inputs. -/
theorem coefficient_exists {a b : ℕ} (v : Fin (a + 1)) (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (n m : ℕ) (B : diagramSpan (degrees s p) (degrees t q) n m) :
    ∃ T : diagramSpan (inlineDegrees v s p) (inlineDegrees v t q) n m,
      (∀ U, T.val (pushInputs (equiv v) (degrees s p) (degrees t q) U) = B.val U) ∧
      atomicMass T = atomicMass B :=
  InputRelabelAtomicMass.exists_reindex (equiv v) B

end ProjectiveTwistorEinsteinGerms.InlineOccurrenceOrder
end
