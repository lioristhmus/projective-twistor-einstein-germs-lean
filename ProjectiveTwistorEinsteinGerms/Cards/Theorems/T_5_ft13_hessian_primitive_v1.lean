module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_hessian_defect_defs_v1

/-!
# Explicit Polynomial and Analytic Trace-Free Hessian Primitive on `ℂ⁴` (FT13)

Statement card bundling the theorems from `FT13HessianPrimitive` (v039):
`ft13_pderiv_comm`, `ft13_euler_poly`, `ft13_euler_poly_second`, `ft13_div_hess`,
`ft13_div_etaMul`, `ft13_div_hess0`, `ft13_lap_of_hess0`, `ft13_hess0PrimitivePoly_hom`,
`ft13_hess0_primitivePoly`, `ft13_eval_hasFDerivAt`, `ft13_eval_differentiable`,
`ft13_fderiv_eval_single`, `ft13_analytic_hess0_primitive`, and
`ft13_analytic_hess0_along_null_ray`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology BigOperators

def T_5_ft13_hessian_primitive_v1 : Prop :=
  -- (1) ft13_pderiv_comm
  (∀ (a b : Index) (p : D5Poly), d5PD a (d5PD b p) = d5PD b (d5PD a p)) ∧
  -- (2) ft13_euler_poly
  (∀ {k : ℕ} {p : D5Poly}, p ∈ d5Hom k →
    ∑ b : Index, MvPolynomial.X b * d5PD b p = (k : ℂ) • p) ∧
  -- (3) ft13_euler_poly_second
  (∀ {k : ℕ} {p : D5Poly}, p ∈ d5Hom (k + 2) →
    ∑ a : Index, ∑ b : Index, MvPolynomial.X a * MvPolynomial.X b * d5Hess p a b =
      ((k + 1 : ℂ) * (k + 2 : ℂ)) • p) ∧
  -- (4) ft13_div_hess
  (∀ (f : D5Poly) (b : Index), d5Div (d5Hess f) b = d5PD b (d5Lap f)) ∧
  -- (5) ft13_div_etaMul
  (∀ (g : D5Poly) (b : Index), d5Div (d5EtaMul g) b = d5PD b g) ∧
  -- (6) ft13_div_hess0
  (∀ (f : D5Poly) (b : Index), d5Div (d5Hess0 f) b = (3 / 4 : ℂ) • d5PD b (d5Lap f)) ∧
  -- (7) ft13_lap_of_hess0
  (∀ {r : ℕ}, r ≠ 0 → ∀ {f : D5Poly}, f ∈ d5Hom (r + 2) →
    d5Lap f = ((4 : ℂ) / (3 * (r : ℂ))) • ∑ b : Index, MvPolynomial.X b * d5Div (d5Hess0 f) b) ∧
  -- (8) ft13_hess0PrimitivePoly_hom
  (∀ {r : ℕ} {A : D5Tensor}, (∀ a b, A a b ∈ d5Hom r) →
    ft13Hess0PrimitivePoly r A ∈ d5Hom (r + 2)) ∧
  -- (9) ft13_hess0_primitivePoly
  (∀ {r : ℕ} (A : d5SymTF r), (Submodule.Quotient.mk A : D5Q (r + 2)) = 0 →
    d5Hess0 (ft13Hess0PrimitivePoly r A.1) = A.1) ∧
  -- (10) ft13_eval_hasFDerivAt
  (∀ (p : D5Poly) (x : HPt),
    HasFDerivAt (fun y : HPt => MvPolynomial.eval y p)
      (∑ c : Index, MvPolynomial.eval x (d5PD c p) •
        (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) x) ∧
  -- (11) ft13_eval_differentiable
  (∀ (p : D5Poly), Differentiable ℂ (fun y : HPt => MvPolynomial.eval y p)) ∧
  -- (12) ft13_fderiv_eval_single
  (∀ (p : D5Poly) (x : HPt) (c : Index),
    fderiv ℂ (fun y : HPt => MvPolynomial.eval y p) x (Pi.single c 1) =
      MvPolynomial.eval x (d5PD c p)) ∧
  -- (13) ft13_analytic_hess0_primitive
  (∀ {ρ : ℝ}, 0 < ρ → ∀ (A : HPt → Index → Index → ℂ),
    (∀ a b : Index, AnalyticOnNhd ℂ (fun x => A x a b) (Metric.ball 0 ρ)) →
    ∀ (A_poly : (r : ℕ) → d5SymTF r),
    (∀ (r : ℕ) (a b : Index) (x : HPt),
      MvPolynomial.eval x ((A_poly r).1 a b) = ampTaylorCoeff (fun t : ℂ => A (t • x) a b) r) →
    (∀ r : ℕ, (Submodule.Quotient.mk (A_poly r) : D5Q (r + 2)) = 0) →
    ∃ f : HPt → ℂ,
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ) ∧
      f 0 = 0 ∧
      fderiv ℂ f 0 = 0 ∧
      ∀ x ∈ Metric.ball (0 : HPt) ρ, ∀ a b : Index,
        ft13AnalyticHess0 f x a b = A x a b) ∧
  -- (14) ft13_analytic_hess0_along_null_ray
  (∀ {U : Set HPt}, IsOpen U → ∀ {f : HPt → ℂ}, AnalyticOnNhd ℂ f U →
    ∀ {x₀ k : HPt},
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * k b = 0) →
    ∀ {t : ℂ}, x₀ + t • k ∈ U →
    iteratedDeriv 2 (fun s : ℂ => f (x₀ + s • k)) t =
      ∑ a : Index, ∑ b : Index, k a * k b * ft13AnalyticHess0 f (x₀ + t • k) a b)

end ProjectiveTwistorEinsteinGerms.Cards
