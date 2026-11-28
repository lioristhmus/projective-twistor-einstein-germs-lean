module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_arrays_bijective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_formula
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The record basis of `Sym^k`: the image of the standard basis under the record equivalence. -/
def S_3_1_residue_encoder_arrays_bijective_v1.recBasis (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℂ (Spinor.symmetricForms ℂ k) :=
  (Pi.basisFun ℂ (Fin (k + 1))).map (Spinor.recordLinearEquiv ℂ k).symm

theorem S_3_1_residue_encoder_arrays_bijective_v1.recBasis_repr (k : ℕ)
    (ψ : Spinor.symmetricForms ℂ k) (i : Fin (k + 1)) :
    (S_3_1_residue_encoder_arrays_bijective_v1.recBasis k).repr ψ i =
      Spinor.generalRecord ℂ ψ i := by
  rw [S_3_1_residue_encoder_arrays_bijective_v1.recBasis, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
  rfl

/-- `mixedComponent a j` is the `(a, j)` coordinate in the product record basis. -/
theorem S_3_1_residue_encoder_arrays_bijective_v1.comp_eq_repr (n m : ℕ)
    (a : Fin (n + 1)) (j : Fin (m + 1)) (U : Spinor.MixedInput ℂ n m) :
    Spinor.mixedComponent ℂ n m a j U =
      ((S_3_1_residue_encoder_arrays_bijective_v1.recBasis n).tensorProduct
        (S_3_1_residue_encoder_arrays_bijective_v1.recBasis m)).repr U (a, j) := by
  induction U using TensorProduct.inductionOn with
  | tmul ψ φ =>
    rw [Spinor.mixedComponent_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      S_3_1_residue_encoder_arrays_bijective_v1.recBasis_repr,
      S_3_1_residue_encoder_arrays_bijective_v1.recBasis_repr, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, hx, hy]

theorem S_3_1_residue_encoder_arrays_bijective_v1.comp_inj (n m : ℕ)
    (U U' : Spinor.MixedInput ℂ n m)
    (h : ∀ (a : Fin (n + 1)) (j : Fin (m + 1)),
      Spinor.mixedComponent ℂ n m a j U = Spinor.mixedComponent ℂ n m a j U') : U = U' := by
  apply ((S_3_1_residue_encoder_arrays_bijective_v1.recBasis n).tensorProduct
    (S_3_1_residue_encoder_arrays_bijective_v1.recBasis m)).repr.injective
  apply Finsupp.ext
  intro p
  rw [← S_3_1_residue_encoder_arrays_bijective_v1.comp_eq_repr,
    ← S_3_1_residue_encoder_arrays_bijective_v1.comp_eq_repr]
  exact h p.1 p.2

theorem S_3_1_residue_encoder_arrays_bijective_v1.comp_surj (n m : ℕ)
    (f : Fin (n + 1) → Fin (m + 1) → ℂ) :
    ∃ U : Spinor.MixedInput ℂ n m,
      ∀ (a : Fin (n + 1)) (j : Fin (m + 1)), Spinor.mixedComponent ℂ n m a j U = f a j := by
  refine ⟨((S_3_1_residue_encoder_arrays_bijective_v1.recBasis n).tensorProduct
    (S_3_1_residue_encoder_arrays_bijective_v1.recBasis m)).equivFun.symm
      (fun p => f p.1 p.2), fun a j => ?_⟩
  rw [S_3_1_residue_encoder_arrays_bijective_v1.comp_eq_repr, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

theorem S_3_1_residue_encoder_arrays_bijective_v1.denom_ne_zero (p q : ℕ) :
    (((Nat.factorial p * Nat.factorial q : ℕ)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))

theorem S_3_1_residue_encoder_arrays_bijective_v1.plus_comp_fin (r : ℕ)
    (V : Spinor.FreePlus ℂ r) (a : Fin (r + 4 + 1)) (j : Fin (r + 1)) :
    residuePlusComp r V a j = Spinor.mixedComponent ℂ (r + 4) r a j V :=
  dite_eq_left ⟨Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt⟩

theorem S_3_1_residue_encoder_arrays_bijective_v1.minus_comp_fin (r : ℕ)
    (V : Spinor.FreeMinus ℂ r) (a : Fin (r + 1)) (j : Fin (r + 4 + 1)) :
    residueMinusComp r V a j = Spinor.mixedComponent ℂ r (r + 4) a j V :=
  dite_eq_left ⟨Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt⟩

theorem S_3_1_residue_encoder_arrays_bijective_v1
    (hform : T_3_1_residue_encoder_formula) : T_3_1_residue_encoder_arrays_bijective := by
  have hf := hform
  unfold T_3_1_residue_encoder_formula at hf
  obtain ⟨hplus, hlow, hminus⟩ := hf
  unfold T_3_1_residue_encoder_arrays_bijective
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U U' h
    funext r
    apply S_3_1_residue_encoder_arrays_bijective_v1.comp_inj
    intro a j
    have e := congrFun (congrFun (congrFun h (r + 4)) a.val) j.val
    rw [hplus U r a.val j.val, hplus U' r a.val j.val,
      div_left_inj' (S_3_1_residue_encoder_arrays_bijective_v1.denom_ne_zero _ _),
      S_3_1_residue_encoder_arrays_bijective_v1.plus_comp_fin,
      S_3_1_residue_encoder_arrays_bijective_v1.plus_comp_fin] at e
    exact e
  · intro c hc
    have hs : ∀ r : ℕ, ∃ V : Spinor.FreePlus ℂ r,
        ∀ (a : Fin (r + 4 + 1)) (j : Fin (r + 1)),
          Spinor.mixedComponent ℂ (r + 4) r a j V =
            c (r + 4) a.val j.val *
              (((Nat.factorial (r + 4 - a.val) * Nat.factorial a.val : ℕ)) : ℂ) :=
      fun r => S_3_1_residue_encoder_arrays_bijective_v1.comp_surj (r + 4) r _
    choose U hU using hs
    refine ⟨U, ?_⟩
    funext n a j
    by_cases h4 : 4 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      rw [hplus U r a j]
      by_cases hin : a ≤ r + 4 ∧ j ≤ r
      · have e0 : residuePlusComp r (U r) a j =
            Spinor.mixedComponent ℂ (r + 4) r ⟨a, Nat.lt_succ_of_le hin.1⟩
              ⟨j, Nat.lt_succ_of_le hin.2⟩ (U r) :=
          S_3_1_residue_encoder_arrays_bijective_v1.plus_comp_fin r (U r)
            ⟨a, Nat.lt_succ_of_le hin.1⟩ ⟨j, Nat.lt_succ_of_le hin.2⟩
        have e : Spinor.mixedComponent ℂ (r + 4) r ⟨a, Nat.lt_succ_of_le hin.1⟩
              ⟨j, Nat.lt_succ_of_le hin.2⟩ (U r) =
            c (r + 4) a j * (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ) :=
          hU r _ _
        rw [e0, e,
          mul_div_cancel_right₀ _ (S_3_1_residue_encoder_arrays_bijective_v1.denom_ne_zero _ _)]
      · have e : residuePlusComp r (U r) a j = 0 := dite_eq_right hin
        rw [e, zero_div]
        refine (hc (r + 4) a j ?_).symm
        intro hs
        unfold CechSurvivingIndex at hs
        omega
    · rw [hlow U n a j (by omega)]
      refine (hc n a j ?_).symm
      intro hs
      unfold CechSurvivingIndex at hs
      omega
  · intro U U' h
    funext r
    apply S_3_1_residue_encoder_arrays_bijective_v1.comp_inj
    intro a j
    have e := congrFun (congrFun (congrFun h r) a.val) j.val
    rw [hminus U r a.val j.val, hminus U' r a.val j.val,
      div_left_inj' (S_3_1_residue_encoder_arrays_bijective_v1.denom_ne_zero _ _),
      S_3_1_residue_encoder_arrays_bijective_v1.minus_comp_fin,
      S_3_1_residue_encoder_arrays_bijective_v1.minus_comp_fin] at e
    exact e
  · intro c hc
    have hs : ∀ r : ℕ, ∃ V : Spinor.FreeMinus ℂ r,
        ∀ (a : Fin (r + 1)) (j : Fin (r + 4 + 1)),
          Spinor.mixedComponent ℂ r (r + 4) a j V =
            c r a.val j.val *
              (((Nat.factorial (r - a.val) * Nat.factorial a.val : ℕ)) : ℂ) :=
      fun r => S_3_1_residue_encoder_arrays_bijective_v1.comp_surj r (r + 4) _
    choose U hU using hs
    refine ⟨U, ?_⟩
    funext n a j
    rw [hminus U n a j]
    by_cases hin : a ≤ n ∧ j ≤ n + 4
    · have e0 : residueMinusComp n (U n) a j =
          Spinor.mixedComponent ℂ n (n + 4) ⟨a, Nat.lt_succ_of_le hin.1⟩
            ⟨j, Nat.lt_succ_of_le hin.2⟩ (U n) :=
        S_3_1_residue_encoder_arrays_bijective_v1.minus_comp_fin n (U n)
          ⟨a, Nat.lt_succ_of_le hin.1⟩ ⟨j, Nat.lt_succ_of_le hin.2⟩
      have e : Spinor.mixedComponent ℂ n (n + 4) ⟨a, Nat.lt_succ_of_le hin.1⟩
            ⟨j, Nat.lt_succ_of_le hin.2⟩ (U n) =
          c n a j * (((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ) :=
        hU n _ _
      rw [e0, e,
        mul_div_cancel_right₀ _ (S_3_1_residue_encoder_arrays_bijective_v1.denom_ne_zero _ _)]
    · have e : residueMinusComp n (U n) a j = 0 := dite_eq_right hin
      rw [e, zero_div]
      refine (hc n a j ?_).symm
      intro hs
      unfold CechSurvivingIndex at hs
      omega

end ProjectiveTwistorEinsteinGerms.Cards
