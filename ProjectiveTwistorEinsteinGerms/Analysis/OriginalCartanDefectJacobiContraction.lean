module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanCoframeDefect

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanDefectJacobiContraction

open FiniteCurvature OriginalCartanTransport OriginalCartanCoframeDefect
open OriginalActualCoefficientJacobiR1
open scoped BigOperators

private theorem sum_swap_first_third {N : ℕ} (f : Fin N → Fin N → Fin N → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Pure finite contraction of the displayed coefficient Jacobi. No anchor
faithfulness, invertibility or coordinate enumeration is used. -/
theorem finite_Jacobi_contraction {N : ℕ}
    (c : Fin N → Fin N → Fin N → ℂ)
    (d : Fin N → Fin N → Fin N → Fin N → ℂ) (n : Fin N)
    (hJ : ∀ l m k, d n l m k-d l n m k+d m n l k+
      ∑ q, (c n q k*c l m q-c q m k*c n l q-c l q k*c n m q) = 0)
    (u v : Fin N → ℂ) (k : Fin N) :
    (∑ l, ∑ m, d n l m k*u l*v m) -
      (∑ r, (∑ l, u l*d l n r k)*v r) +
      (∑ r, (∑ l, v l*d l n r k)*u r) +
      (∑ q, c n q k*(∑ l, ∑ m, c l m q*u l*v m)) -
      (∑ l, ∑ m, c l m k*(∑ q, c n q l*u q)*v m) -
      (∑ l, ∑ m, c l m k*u l*(∑ q, c n q m*v q)) = 0 := by
  have hp₁ : (∑ r, (∑ l, u l*d l n r k)*v r) =
      ∑ l, ∑ m, d l n m k*u l*v m := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hp₂ : (∑ r, (∑ l, v l*d l n r k)*u r) =
      ∑ l, ∑ m, d m n l k*u l*v m := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hCB : (∑ q, c n q k*(∑ l, ∑ m, c l m q*u l*v m)) =
      ∑ l, ∑ m, ∑ q, c n q k*c l m q*u l*v m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hBu : (∑ l, ∑ m, c l m k*(∑ q, c n q l*u q)*v m) =
      ∑ l, ∑ m, ∑ q, c q m k*c n l q*u l*v m := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [sum_swap_first_third]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hBv : (∑ l, ∑ m, c l m k*u l*(∑ q, c n q m*v q)) =
      ∑ l, ∑ m, ∑ q, c l q k*c n m q*u l*v m := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hcontract : (∑ l, ∑ m,
      (d n l m k-d l n m k+d m n l k+
        ∑ q, (c n q k*c l m q-c q m k*c n l q-c l q k*c n m q))*u l*v m) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro m _
    rw [hJ l m k]
    simp
  rw [hp₁,hp₂,hCB,hBu,hBv]
  simp only [add_mul,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hcontract
  linear_combination hcontract

/-- Coefficient-only time variation of the original evaluated bracket. -/
def bracketVariation (n : Fin 10) (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (u v : Column) : Column := fun k =>
  ∑ l : Fin 10, ∑ m : Fin 10, e (direction n (actualCoefficient l m k))*u l*v m

/-- Actual old-anchor variation of C_n, applied to a second column. -/
def operatorVariation (n : Fin 10) (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (u v : Column) : Column := fun k =>
  ∑ r : Fin 10, (∑ l : Fin 10, u l*e (direction l (actualCoefficient n r k)))*v r

/-- The SAME original coefficient Jacobi cancels exactly the residual in the
old-old defect time ODE, before any coframe or rank hypothesis. -/
theorem original_Jacobi_contraction (n : Fin 10) (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (u v : Column) :
    bracketVariation n e u v-operatorVariation n e u v+operatorVariation n e v u+
      coefficientOperator n e (coefficientBracket e u v)-
      coefficientBracket e (coefficientOperator n e u) v-
      coefficientBracket e u (coefficientOperator n e v) = 0 := by
  funext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.zero_apply,bracketVariation,operatorVariation,
    coefficientBracket,coefficientOperator_apply]
  exact finite_Jacobi_contraction (fun l m k => e (actualCoefficient l m k))
    (fun p l m k => e (direction p (actualCoefficient l m k))) n
    (fun l m k => evaluated_coefficient_Jacobi e n l m k) u v k

end ProjectiveTwistorEinsteinGerms.OriginalCartanDefectJacobiContraction
