module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology BigOperators

theorem S_6_3_finite_projection_polynomial_analytic_v1.jetLift_eq_sum_coeff
    (basic : T_5_jet_coeff_basic)
    (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), (jetCoeff N a k) * ε ^ k := by
  have polynomial : coefficientPolynomial N a =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (jetCoeff N a k) * Polynomial.X ^ k := by
    ext m
    change jetCoeff N a m = _
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]
    by_cases h : m ≤ N
    · simp [h]
    · simp only [ite_eq_right h,(basic N).2.2.1 a m (Nat.lt_of_not_ge h)]
  unfold jetLift
  rw [polynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]

theorem S_6_3_finite_projection_polynomial_analytic_v1.main
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X} (openU : IsOpen U)
    (field : ∀ j, JetHolomorphicOn N (fun x => D x j) U) (x : X) (hx : x ∈ U) (ε : ℂ) :
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε,x) := by
  apply AnalyticAt.pi
  intro j
  simp only [finiteProjectionPolynomial,
    S_6_3_finite_projection_polynomial_analytic_v1.jetLift_eq_sum_coeff basic]
  apply Finset.analyticAt_fun_sum
  intro k _
  have h := osgood X U (fun x => jetCoeff N (D x j) k) openU (field j k) x hx
  have spatial : AnalyticAt ℂ (fun z : ℂ × X => jetCoeff N (D z.2 j) k) (ε,x) :=
    AnalyticAt.comp_of_eq (g := fun x => jetCoeff N (D x j) k) (f := Prod.snd)
      (x := (ε,x)) h analyticAt_snd rfl
  exact spatial.fun_mul (analyticAt_fst.pow k)

theorem S_6_3_finite_projection_polynomial_analytic_v1 (h₁ : T_holo_osgood)
    (h₂ : T_5_jet_coeff_basic) : T_6_3_finite_projection_polynomial_analytic := by
  unfold T_6_3_finite_projection_polynomial_analytic
  exact S_6_3_finite_projection_polynomial_analytic_v1.main h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
