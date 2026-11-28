module

public import ProjectiveTwistorEinsteinGerms.Spinor.SelectedRealParameters
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalRealForm

/-!
# Actual finite real coordinates for both original chiral free inputs

The negative tensor factors have the source's opposite order. Conjugation
and that swap give an actual real linear equivalence. Its graph is the full
Lorentz-real input space, with no extra relation on the positive tensor.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedLorentzPrefix

open Module Spinor SelectedCoherentBasis
open scoped BigOperators ComplexConjugate

def conjugateFlip (r : ℕ) :
    RecordSpace r ≃ₗ[ℝ] ((Fin (r + 1) × Fin (r + 5)) → ℂ) where
  toFun z k := conj (z (k.2, k.1))
  invFun z k := conj (z (k.2, k.1))
  left_inv z := by funext k; exact starRingEnd_self_apply (z k)
  right_inv z := by funext k; exact starRingEnd_self_apply (z k)
  map_add' z w := by funext k; exact map_add (starRingEnd ℂ) _ _
  map_smul' a z := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]

def negativeEquiv (r : ℕ) : FreePlus ℂ r ≃ₗ[ℝ] FreeMinus ℂ r :=
  ((mixedRecordLinearEquiv ℂ (r + 4) r).restrictScalars ℝ).trans
    ((conjugateFlip r).trans ((mixedRecordLinearEquiv ℂ r (r + 4)).symm.restrictScalars ℝ))

theorem negative_component (r : ℕ) (U : FreePlus ℂ r) (a : Fin (r + 5)) (j : Fin (r + 1)) :
    mixedComponent ℂ r (r + 4) j a (negativeEquiv r U) =
      conj (mixedComponent ℂ (r + 4) r a j U) := by
  rw [← mixedRecordLinearEquiv_apply, ← mixedRecordLinearEquiv_apply]
  change (mixedRecordLinearEquiv ℂ r (r + 4))
    ((mixedRecordLinearEquiv ℂ r (r + 4)).symm _) (j, a) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem negative_coherent (r : ℕ) (z : ℂ) :
    negativeEquiv r (coherentPlus r z) = coherentMixed r (r + 4) z (conj z) := by
  apply mixedComponent_ext ℂ
  intro j a
  rw [negative_component, mixedComponent_coherentMixed]
  change conj (mixedComponent ℂ (r + 4) r a j (coherentMixed (r + 4) r z (conj z))) = _
  rw [mixedComponent_coherentMixed]
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  exact mul_comm _ _

def realPairs (r : ℕ) : Submodule ℝ (FreePlus ℂ r × FreeMinus ℂ r) where
  carrier := {U | U.2 = negativeEquiv r U.1}
  zero_mem' := (map_zero (negativeEquiv r)).symm
  add_mem' := by
    intro U V hU hV
    change U.2 = negativeEquiv r U.1 at hU
    change V.2 = negativeEquiv r V.1 at hV
    change U.2 + V.2 = negativeEquiv r (U.1 + V.1)
    rw [map_add, ← hU, ← hV]
  smul_mem' := by
    intro a U hU
    change U.2 = negativeEquiv r U.1 at hU
    change a • U.2 = negativeEquiv r (a • U.1)
    rw [map_smul, ← hU]

theorem mem_realPairs_iff (r : ℕ) (U : FreePlus ℂ r × FreeMinus ℂ r) :
    U ∈ realPairs r ↔ ∀ (a : Fin (r + 5)) (j : Fin (r + 1)),
      mixedComponent ℂ r (r + 4) j a U.2 = conj (mixedComponent ℂ (r + 4) r a j U.1) := by
  constructor
  · intro h a j
    change U.2 = negativeEquiv r U.1 at h
    rw [h, negative_component]
  · intro h
    change U.2 = negativeEquiv r U.1
    apply mixedComponent_ext ℂ
    intro j a
    rw [h a j, negative_component]

def graphEquiv (r : ℕ) : FreePlus ℂ r ≃ₗ[ℝ] ↥(realPairs r) where
  toFun U := ⟨(U, negativeEquiv r U), rfl⟩
  invFun U := U.val.1
  left_inv U := rfl
  right_inv U := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact U.property.symm
  map_add' U V := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact map_add (negativeEquiv r) U V
  map_smul' a U := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact map_smul (negativeEquiv r) a U

def parametersEquiv (N : ℕ) (r : Fin (N + 1)) :
    SelectedRealParameters.Parameters N r ≃ₗ[ℝ] ↥(realPairs r.val) :=
  (SelectedRealParameters.synthesis N r).trans (graphEquiv r.val)

abbrev ComplexIndex (N : ℕ) := Σ r : Fin (N + 1), BasisIndex N r
abbrev RealIndex (N : ℕ) := ComplexIndex N × Fin 2
abbrev Parameters (N : ℕ) := RealIndex N → ℝ
abbrev Prefix (N : ℕ) := (r : Fin (N + 1)) → ↥(realPairs r.val)

def regroup (N : ℕ) :
    Parameters N ≃ₗ[ℝ] ((r : Fin (N + 1)) → SelectedRealParameters.Parameters N r) where
  toFun c r i := c (⟨r, i.1⟩, i.2)
  invFun c i := c i.1.1 (i.1.2, i.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def synthesis (N : ℕ) : Parameters N ≃ₗ[ℝ] Prefix N :=
  (regroup N).trans (LinearEquiv.piCongrRight (fun r => parametersEquiv N r))

theorem card_realIndex (N : ℕ) :
    Fintype.card (RealIndex N) = 2 * ∑ r : Fin (N + 1), (r.val + 5) * (r.val + 1) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [card_basisIndex]
  exact Nat.mul_comm _ _

def lists (N : ℕ) (U : Prefix N) : FreeLists ℂ := fun r =>
  if h : r ≤ N then (U ⟨r, Nat.lt_succ_of_le h⟩).val else 0

theorem lists_lorentzReal (N : ℕ) (U : Prefix N) : FiniteCurvature.LorentzRealPrefix N (lists N U) := by
  intro r h a j
  simp only [lists, dite_eq_left h]
  exact (mem_realPairs_iff r (U ⟨r, Nat.lt_succ_of_le h⟩).val).mp
    (U ⟨r, Nat.lt_succ_of_le h⟩).property a j

def prefixOfLists (N : ℕ) (U : FreeLists ℂ) (hU : FiniteCurvature.LorentzRealPrefix N U) : Prefix N :=
  fun r => ⟨U r.val, (mem_realPairs_iff r.val (U r.val)).mpr
    (hU r.val (Nat.le_of_lt_succ r.isLt))⟩

theorem every_original_real_prefix (N : ℕ) (U : FreeLists ℂ)
    (hU : FiniteCurvature.LorentzRealPrefix N U) :
    ∃ c : Parameters N, ∀ r, r ≤ N → lists N (synthesis N c) r = U r := by
  refine ⟨(synthesis N).symm (prefixOfLists N U hU), ?_⟩
  intro r hr
  rw [LinearEquiv.apply_symm_apply]
  simp only [lists, dite_eq_left hr, prefixOfLists]

end ProjectiveTwistorEinsteinGerms.SelectedLorentzPrefix
