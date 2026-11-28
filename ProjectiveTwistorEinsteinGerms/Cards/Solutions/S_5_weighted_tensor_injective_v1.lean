module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_tensor_injective
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

private abbrev aa : Index := (0,0)
private abbrev bb : Index := (0,1)
private abbrev cc : Index := (1,0)
private abbrev dd : Index := (1,1)

theorem S_5_weighted_tensor_injective_v1 : T_5_weighted_tensor_injective := by
  intro R n A hR hA hv
  have hs (i j : Index) : A i j = A j i := by
    have hs' := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hA).1).2
    have h : A i j - A j i = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp hs' i) j)
    exact sub_eq_zero.mp h
  have htrace : d5Trace A = 0 := (Submodule.mem_inf.mp hA).2
  have tr : A aa dd - A bb cc - A cc bb + A dd aa = 0 := by
    simpa [d5Trace, d5Ev2, d5Ev1, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, epsilonUpper, epsilonLower, aa, bb, cc, dd, sub_eq_add_neg, add_assoc]
      using htrace
  have test (s t : Bool) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :=
    hv (s,t) (x,y) (by simp [p1p1ChartDomain, p1p1Domain, hx.trans_lt hR, hy.trans_lt hR])
  have A0 := test false false 0 0 (by simp) (by simp)
  have B0 := test false true 0 0 (by simp) (by simp)
  have C0 := test true false 0 0 (by simp) (by simp)
  have D0 := test true true 0 0 (by simp) (by simp)
  have AB := test false false 0 1 (by simp) (by simp)
  have AC := test false false 1 0 (by simp) (by simp)
  have BD := test false true 1 0 (by simp) (by simp)
  have CD := test true false 0 1 (by simp) (by simp)
  have all := test false false 1 1 (by simp) (by simp)
  simp [wTensorValue, Fintype.sum_prod_type, Fin.sum_univ_two, wNullFrame, wSpin] at A0 B0 C0 D0 AB AC BD CD all
  have ab : A aa bb = 0 := by
    rw [hs bb aa] at AB
    apply (mul_eq_zero_iff_left (by norm_num : (2 : D5Poly) ≠ 0)).mp
    linear_combination AB - A0 - B0
  have ac : A aa cc = 0 := by
    rw [hs cc aa] at AC
    apply (mul_eq_zero_iff_left (by norm_num : (2 : D5Poly) ≠ 0)).mp
    linear_combination AC - A0 - C0
  have bd : A bb dd = 0 := by
    rw [hs dd bb] at BD
    apply (mul_eq_zero_iff_left (by norm_num : (2 : D5Poly) ≠ 0)).mp
    linear_combination BD - B0 - D0
  have cd : A cc dd = 0 := by
    rw [hs dd cc] at CD
    apply (mul_eq_zero_iff_left (by norm_num : (2 : D5Poly) ≠ 0)).mp
    linear_combination CD - C0 - D0
  rw [hs dd aa, hs cc bb] at tr all
  rw [hs bb aa, hs cc aa, hs dd bb, hs dd cc] at all
  have ad : A aa dd = 0 := by
    apply (mul_eq_zero_iff_left (by norm_num : (4 : D5Poly) ≠ 0)).mp
    linear_combination all + tr - A0 - B0 - C0 - D0 - 2*ab - 2*ac - 2*bd - 2*cd
  have bc : A bb cc = 0 := by
    apply (mul_eq_zero_iff_left (by norm_num : (2 : D5Poly) ≠ 0)).mp
    linear_combination 2*ad - tr
  funext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | assumption |
      exact (hs _ _).trans ab | exact (hs _ _).trans ac | exact (hs _ _).trans ad |
      exact (hs _ _).trans bc | exact (hs _ _).trans bd | exact (hs _ _).trans cd

end ProjectiveTwistorEinsteinGerms.Cards
