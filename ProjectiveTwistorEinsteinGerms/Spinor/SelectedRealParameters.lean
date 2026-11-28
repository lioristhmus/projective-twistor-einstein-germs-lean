module

public import ProjectiveTwistorEinsteinGerms.Spinor.SelectedCoherentBasis
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Two independent real parameters for each selected coherent vector

The original complex mixed tensor space is restricted to real scalars. The
maps below are actual inverse linear maps, not a dimension-only argument.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedRealParameters

open Module Spinor SelectedCoherentBasis
open scoped BigOperators

abbrev RealIndex (N : ℕ) (r : Fin (N + 1)) := BasisIndex N r × Fin 2
abbrev Parameters (N : ℕ) (r : Fin (N + 1)) := RealIndex N r → ℝ

def coefficients (N : ℕ) (r : Fin (N + 1)) :
    Parameters N r ≃ₗ[ℝ] (BasisIndex N r → ℂ) where
  toFun c i := Complex.basisOneI.equivFun.symm (fun j => c (i, j))
  invFun c i := Complex.basisOneI.equivFun (c i.1) i.2
  left_inv c := by
    funext i
    exact congrFun (Complex.basisOneI.equivFun.apply_symm_apply (fun j => c (i.1, j))) i.2
  right_inv c := by
    funext i
    exact Complex.basisOneI.equivFun.symm_apply_apply (c i)
  map_add' c d := by
    funext i
    exact map_add Complex.basisOneI.equivFun.symm (fun j => c (i, j)) (fun j => d (i, j))
  map_smul' a c := by
    funext i
    change Complex.basisOneI.equivFun.symm (a • (fun j => c (i, j))) =
      a • Complex.basisOneI.equivFun.symm (fun j => c (i, j))
    exact map_smul Complex.basisOneI.equivFun.symm a (fun j => c (i, j))

theorem coefficients_apply (N : ℕ) (r : Fin (N + 1)) (c : Parameters N r) (i : BasisIndex N r) :
    coefficients N r c i = (c (i, 0) : ℂ) + (c (i, 1) : ℂ) * Complex.I := by
  change Complex.basisOneI.equivFun.symm (fun j => c (i, j)) = _
  have hb0 : Complex.basisOneI 0 = 1 := congrFun Complex.coe_basisOneI 0
  have hb1 : Complex.basisOneI 1 = Complex.I := congrFun Complex.coe_basisOneI 1
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_two, hb0, hb1]
  simp only [Complex.real_smul, mul_one]

def synthesis (N : ℕ) (r : Fin (N + 1)) : Parameters N r ≃ₗ[ℝ] FreePlus ℂ r.val :=
  (coefficients N r).trans ((coordinates N r).symm.restrictScalars ℝ)

theorem synthesis_sum (N : ℕ) (r : Fin (N + 1)) (c : Parameters N r) :
    synthesis N r c = ∑ i, coefficients N r c i • coherentPlus r.val (point N r i) := by
  change (complexBasis N r).equivFun.symm (coefficients N r c) = _
  rw [Basis.equivFun_symm_apply]
  simp_rw [basis_eq_coherent]

def realBasis (N : ℕ) (r : Fin (N + 1)) : Basis (RealIndex N r) ℝ (FreePlus ℂ r.val) :=
  Basis.ofEquivFun (synthesis N r).symm

theorem realBasis_coordinates (N : ℕ) (r : Fin (N + 1)) (U : FreePlus ℂ r.val)
    (i : RealIndex N r) : (realBasis N r).repr U i = (synthesis N r).symm U i :=
  Basis.ofEquivFun_repr_apply (synthesis N r).symm U i

theorem card_realIndex (N : ℕ) (r : Fin (N + 1)) :
    Fintype.card (RealIndex N r) = 2 * ((r.val + 5) * (r.val + 1)) := by
  rw [Fintype.card_prod, card_basisIndex, Fintype.card_fin]
  exact Nat.mul_comm _ _

end ProjectiveTwistorEinsteinGerms.SelectedRealParameters
