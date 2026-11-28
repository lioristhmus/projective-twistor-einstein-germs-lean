module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTensorTimeDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AbsolutePolynomialPowerSeries

open Finset
open scoped BigOperators

/-- Absolute convergence and the actual value,at ONE fixed time shared by every polynomial. -/
def AbsHasSum (F : PowerSeries ℂ) (z a : ℂ) : Prop :=
  Summable (fun n => ‖z^n*PowerSeries.coeff n F‖) ∧ HasSum (fun n => z^n*PowerSeries.coeff n F) a

theorem weighted_coeff_mul (F G : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    z^n*PowerSeries.coeff n (F*G) =
      ∑ i ∈ range (n+1), (z^i*PowerSeries.coeff i F)*(z^(n-i)*PowerSeries.coeff (n-i) G) := by
  have hc : PowerSeries.coeff n (F*G) =
      ∑ i ∈ range (n+1), PowerSeries.coeff i F*PowerSeries.coeff (n-i) G := by
    rw [PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F*PowerSeries.coeff b G) n
  rw [hc,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hp : z^i*z^(n-i) = z^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [← hp]
  ring

theorem absHasSum_constant (a z : ℂ) : AbsHasSum (PowerSeries.C a) z a := by
  have he : (fun n : ℕ => z^n*PowerSeries.coeff n (PowerSeries.C a)) =
      (fun n => if n = 0 then a else 0) := by
    funext n
    by_cases h : n = 0 <;> simp [PowerSeries.coeff_C,h]
  have hs : HasSum (fun n : ℕ => z^n*PowerSeries.coeff n (PowerSeries.C a)) a := by
    rw [he]
    exact hasSum_ite_eq 0 a
  have hn : (fun n : ℕ => ‖z^n*PowerSeries.coeff n (PowerSeries.C a)‖) =
      (fun n => if n = 0 then ‖a‖ else 0) := by
    funext n
    rw [congrFun he n]
    split_ifs <;> simp
  refine ⟨?_,hs⟩
  rw [hn]
  exact (hasSum_ite_eq 0 ‖a‖).summable

theorem absHasSum_add (F G : PowerSeries ℂ) (z a b : ℂ)
    (hf : AbsHasSum F z a) (hg : AbsHasSum G z b) : AbsHasSum (F+G) z (a+b) := by
  have hn : Summable (fun n => ‖z^n*PowerSeries.coeff n F+z^n*PowerSeries.coeff n G‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_add_le _ _) (hf.1.add hg.1)
  exact ⟨by simpa only [map_add,mul_add] using hn,
    by simpa only [map_add,mul_add] using hf.2.add hg.2⟩

theorem absHasSum_mul (F G : PowerSeries ℂ) (z a b : ℂ)
    (hf : AbsHasSum F z a) (hg : AbsHasSum G z b) : AbsHasSum (F*G) z (a*b) := by
  have hn := summable_norm_sum_mul_range_of_summable_norm hf.1 hg.1
  have hs := hasSum_sum_range_mul_of_summable_norm hf.1 hg.1
  rw [hf.2.tsum_eq,hg.2.tsum_eq] at hs
  exact ⟨by simpa only [← weighted_coeff_mul] using hn,
    by simpa only [← weighted_coeff_mul] using hs⟩

/-- Every finite polynomial keeps the SAME time;no polynomial-dependent radius choice. -/
theorem polynomial_absHasSum {σ : Type*} (F : σ → PowerSeries ℂ) (a : σ → ℂ) (z : ℂ)
    (hF : ∀ x, AbsHasSum (F x) z (a x)) (P : MvPolynomial σ ℂ) :
    AbsHasSum (MvPolynomial.aeval F P) z (MvPolynomial.aeval a P) := by
  refine MvPolynomial.induction_on
    (motive := fun p : MvPolynomial σ ℂ => AbsHasSum (MvPolynomial.aeval F p) z (MvPolynomial.aeval a p))
    P ?_ ?_ ?_
  · intro c
    simpa using absHasSum_constant c z
  · intro p q hp hq
    simpa only [map_add] using absHasSum_add _ _ z _ _ hp hq
  · intro p x hp
    simpa only [map_mul,MvPolynomial.aeval_X] using absHasSum_mul _ _ z _ _ hp (hF x)

end ProjectiveTwistorEinsteinGerms.AbsolutePolynomialPowerSeries
