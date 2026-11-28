module

public import ProjectiveTwistorEinsteinGerms.Spinor.GeneralRecords
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedFreeIndexPolynomial

open FixedTangent MvPolynomial
open scoped BigOperators

abbrev Poly := MvPolynomial SpinIndex ℂ
abbrev FreePoly := SpinIndex → Poly

/-- The literal source polynomial u^a T_a, in the fixed two spin coordinates. -/
def contract (T : FreePoly) : Poly := X 0 * T 0 + X 1 * T 1

/-- Source U_(q+1): division by the total degree, with no binomial rescaling. -/
def upper (q : ℕ) (g : Poly) (a : SpinIndex) : Poly :=
  (((q + 1 : ℕ) : ℂ))⁻¹ • pderiv a g

/-- The source orientation is iota(f)_0=-u^1 f and iota(f)_1=u^0 f. -/
def lower (f : Poly) (a : SpinIndex) : Poly :=
  if a = 0 then -(X 1 * f) else X 0 * f

def strip (q : ℕ) (T : FreePoly) : Poly :=
  (((q + 1 : ℕ) : ℂ))⁻¹ • (pderiv 0 (T 1) - pderiv 1 (T 0))

theorem degree_cast_ne_zero (q : ℕ) : ((q + 1 : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero q

theorem euler_two (q : ℕ) (P : Poly) (h : P.IsHomogeneous q) :
    X 0 * pderiv 0 P + X 1 * pderiv 1 P = (q : ℂ) • P := by
  classical
  have he : (∑ a : SpinIndex, X a * pderiv a P) = q • P := by
    rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
      AddMonoidAlgebra.supported_eq_span_single] at h
    refine Submodule.span_induction ?_ ?_ (fun p s _ _ hp hs => ?_) (fun c p _ hp => ?_) h
    · rintro _ ⟨m, hm, rfl⟩
      simp only [single_eq_monomial, X_mul_pderiv_monomial, ← Finset.sum_smul]
      congr 1
      simpa only [Finsupp.degree_eq_sum] using (show m.degree = q from hm)
    · simp
    · simp only [map_add, mul_add, Finset.sum_add_distrib, nsmul_add, hp, hs]
    · simp only [(pderiv _).map_smul, mul_smul_comm, ← Finset.smul_sum, hp]
      exact smul_comm c q p
  simpa only [Fin.sum_univ_two, Nat.cast_smul_eq_nsmul] using he

theorem upper_scaled (q : ℕ) (g : Poly) (a : SpinIndex) :
    ((q + 1 : ℕ) : ℂ) • upper q g a = pderiv a g := by
  rw [upper, smul_smul, mul_inv_cancel₀ (degree_cast_ne_zero q), one_smul]

theorem strip_scaled (q : ℕ) (T : FreePoly) :
    ((q + 1 : ℕ) : ℂ) • strip q T = pderiv 0 (T 1) - pderiv 1 (T 0) := by
  rw [strip, smul_smul, mul_inv_cancel₀ (degree_cast_ne_zero q), one_smul]

theorem lower_smul (c : ℂ) (f : Poly) (a : SpinIndex) :
    lower (c • f) a = c • lower f a := by
  fin_cases a <;> simp [lower]

theorem contract_lower (f : Poly) : contract (lower f) = 0 := by
  simp [contract, lower]
  ring

/-- The source decomposition, proved directly from Euler's identity. The
same equality also holds at q=0, where the lower part is zero. -/
theorem strip_decomposition (q : ℕ) (T : FreePoly)
    (h : ∀ a, (T a).IsHomogeneous q) :
    T = fun a => upper q (contract T) a + lower (strip q T) a := by
  funext a
  apply (smul_right_inj (degree_cast_ne_zero q)).mp
  rw [smul_add, upper_scaled, ← lower_smul, strip_scaled]
  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← euler_two q (T a) (h a)]
  fin_cases a <;> simp [contract, lower] <;> ring

theorem contract_upper (q : ℕ) (g : Poly) (h : g.IsHomogeneous (q + 1)) :
    contract (upper q g) = g := by
  unfold contract upper
  rw [mul_smul_comm, mul_smul_comm, ← smul_add, euler_two (q + 1) g h,
    smul_smul, inv_mul_cancel₀ (degree_cast_ne_zero q), one_smul]

theorem strip_upper (q : ℕ) (g : Poly) : strip q (upper q g) = 0 := by
  unfold strip upper
  simp only [(pderiv _).map_smul]
  rw [pderiv_comm (0 : SpinIndex) 1, sub_self, smul_zero]

theorem strip_lower (n : ℕ) (f : Poly) (h : f.IsHomogeneous n) :
    strip (n + 1) (lower f) = f := by
  apply (smul_right_inj (degree_cast_ne_zero (n + 1))).mp
  rw [strip_scaled]
  have he : (((n + 1 + 1 : ℕ) : ℂ)) • f =
      (X 0 * pderiv 0 f + X 1 * pderiv 1 f) + f + f := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← euler_two n f h]
  rw [he]
  simp [lower]
  ring

theorem homogeneous_zero_derivative (P : Poly) (h : P.IsHomogeneous 0) (a : SpinIndex) :
    pderiv a P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

theorem degree_zero_strip (T : FreePoly) (h : ∀ a, (T a).IsHomogeneous 0) : strip 0 T = 0 := by
  unfold strip
  rw [homogeneous_zero_derivative _ (h 1), homogeneous_zero_derivative _ (h 0), sub_zero, smul_zero]

theorem degree_zero_upper (T : FreePoly) (h : ∀ a, (T a).IsHomogeneous 0) :
    T = upper 0 (contract T) := by
  have he := strip_decomposition 0 T h
  rw [degree_zero_strip T h] at he
  funext a
  have ha := congrFun he a
  simpa [lower] using ha

theorem derivative_contract (T : FreePoly) (a : SpinIndex) :
    pderiv a (contract T) = T a + contract (fun c => pderiv a (T c)) := by
  fin_cases a <;> simp [contract] <;> ring

/-- The source's second opening formula for every positive N=n+1. No
diagram equation is assumed here; its contraction can be substituted later. -/
theorem normalized_opened_derivative (n : ℕ) (T : FreePoly) (a : SpinIndex) :
    (((n + 1 : ℕ) : ℂ))⁻¹ • contract (fun c => pderiv a (T c)) =
      ((((n + 2 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) •
        upper (n + 1) (contract T) a - (((n + 1 : ℕ) : ℂ))⁻¹ • T a := by
  have h := upper_scaled (n + 1) (contract T) a
  rw [derivative_contract] at h
  rw [div_eq_mul_inv,
    mul_comm (((n + 2 : ℕ) : ℂ)) ((((n + 1 : ℕ) : ℂ))⁻¹), mul_smul, ← smul_sub, h]
  congr 1
  ring

end ProjectiveTwistorEinsteinGerms.NormalizedFreeIndexPolynomial
end
