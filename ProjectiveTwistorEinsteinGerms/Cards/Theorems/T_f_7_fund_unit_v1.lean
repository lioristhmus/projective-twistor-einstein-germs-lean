module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Finite Fundamental Unit & Parameter-Jet Calculus Helper (`T_f_7_fund_unit_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Proposition F.7 Part 1 (finite fundamental unit `U_N(t, ε)`, Magnus logarithm `X_N`, and
amplitude-jet agreement) together with the parameter-jet algebra homomorphism laws and
jet right-inverse / adjoint-analyticity lemmas for Stage-1 modularity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-1 helper statement for Proposition F.7: Clause (3) (finite fundamental unit `U_N`,
Magnus log, jet agreement), parameter-jet product/adjoint/analyticity laws, jet right-inverse,
and analyticity of `Ad(U_N)` on constant symbols. -/
def T_f_7_fund_unit_v1 : Prop :=
  -- (1) Clause (3) of Proposition F.7:
  (∀ (N : ℕ) (R_a : ℝ) (U : Set F1PhasePt) (B : ℂ → F1ZSym),
      0 < R_a → U ⊆ f1ConicSector →
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U B →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn U (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
      let b : ℕ → F1ZSym := fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
      let B_N : ℂ → F1JetSym N := f4FinitePathGen N b
      let U_N : ℂ → F1JetSym N := f4FiniteFundUnitAt N b
      let U1 : F1JetSym N := f4FiniteFundUnit N b
      (∀ k : ℕ, f1ZIsAnalytic 1 U (b k) ∧ f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k))) ∧
      (∀ t : ℂ, ∀ r ≤ N, f1ZIsAnalytic N U (f1JetCoeff N r (U_N t))) ∧
      f1JetEqOn N U (U_N 0) (f1JetOne N) ∧
      (∀ (t : ℂ) (k : ℕ), k ≤ N → ∀ (d : ℤ), ∀ q ∈ U,
        HasDerivAt (fun τ => f1JetCoeff N k (U_N τ) d q.1 q.2)
          (f1JetCoeff N k (f1JetProd N 1 N (B_N t) (U_N t)) d q.1 q.2) t) ∧
      (∀ t : ℂ, f1JetIsUnitary N N U (U_N t)) ∧
      (∃ X_N : F1JetSym N,
        (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧
        f1JetInIdeal N U X_N ∧
        f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧
        f1JetEqOn N U (f1JetExp N X_N) U1) ∧
      (∀ (m : ℤ) (P0 : F1ZSym) (A : ℂ → F1ZSym),
        f1ZIsAnalytic m U P0 →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) U A →
        f1ZEqOn U (A 0) P0 →
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
          HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B a) (A a) d q.1 q.2) a) →
        f1JetEqOn N U (f4ParamJet N 0 A)
          (f1JetAd N N m U1 (f1JetAdjoint N N U1)
            (f1JetOfCoeffs N fun k => if k = 0 then P0 else f1ZZero)))) ∧
  -- (2) Parameter-jet product homomorphism:
  (∀ (a0 : ℂ) (r_a : ℝ) (U : Set F1PhasePt) (N : ℕ) (m n : ℤ) (F G : ℂ → F1ZSym),
      0 < r_a → IsOpen U →
      f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F →
      f4FamilyIsFormalAnalytic n (Metric.ball a0 r_a) U G →
      f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZProd m n (F a) (G a)))
        (f1JetProd N m n (f4ParamJet N a0 F) (f4ParamJet N a0 G))) ∧
  -- (3) Parameter-jet adjoint homomorphism:
  (∀ (a0 : ℂ) (r_a : ℝ) (U : Set F1PhasePt) (N : ℕ) (m : ℤ) (F : ℂ → F1ZSym),
      0 < r_a → IsOpen U → f1IsConic U →
      f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F →
      f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZAdjoint m (F a)))
        (f1JetAdjoint N m (f4ParamJet N a0 F))) ∧
  -- (4) Formal analyticity of parameter-jet coefficients:
  (∀ (a0 : ℂ) (r_a : ℝ) (U : Set F1PhasePt) (N : ℕ) (m : ℤ) (F : ℂ → F1ZSym),
      0 < r_a → f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F →
      ∀ k ≤ N, f1ZIsFormalAnalytic m U (f1JetCoeff N k (f4ParamJet N a0 F))) ∧
  -- (5) Analyticity of Taylor coefficients of an analytic symbol family:
  (∀ (R_a : ℝ) (U : Set F1PhasePt) (m : ℤ) (B : ℂ → F1ZSym),
      0 < R_a → f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) U B →
      ∀ k : ℕ, f1ZIsAnalytic m U (fun d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0)) ∧
  -- (6) Two-sided jet inverse from left inverse for order-`≤ N` normalized units:
  (∀ (N : ℕ) (U : Set F1PhasePt) (L R : F1JetSym N),
      IsOpen U → f1IsConic U →
      (∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r L)) →
      (∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r R)) →
      f1ZEqOn U (f1JetCoeff N 0 R) f1ZOne →
      f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) L R) (f1JetOne N) →
      f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) R L) (f1JetOne N)) ∧
  -- (7) Recursive commutator expansion and analyticity of `Ad(U_N(1))(P_const)`:
  (∀ (N : ℕ) (U : Set F1PhasePt) (m : ℤ) (b : ℕ → F1ZSym) (P : F1ZSym),
      IsOpen U → f1IsConic U →
      (∀ k : ℕ, f1ZIsAnalytic 1 U (b k)) →
      (∀ k : ℕ, f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k))) →
      f1ZIsAnalytic m U P →
      ∃ g : ℕ → F1ZSym,
        g 0 = P ∧
        (∀ r : ℕ, g (r + 1) =
          f1ZSmul (((r + 1 : ℕ) : ℂ))⁻¹
            (fun d y p => ∑ j ∈ Finset.range (r + 1), f1ZComm 1 m (b j) (g (r - j)) d y p)) ∧
        (∀ r : ℕ, f1ZIsAnalytic m U (g r)) ∧
        f1JetEqOn N U
          (f1JetAd N (N : ℤ) m (f4FiniteFundUnit N b) (f1JetAdjoint N (N : ℤ) (f4FiniteFundUnit N b))
            (f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero))
          (f1JetOfCoeffs N g))

end ProjectiveTwistorEinsteinGerms.Cards
