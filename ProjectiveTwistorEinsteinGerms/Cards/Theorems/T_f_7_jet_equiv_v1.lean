module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Finite Normalized Equivalence & Leibniz Overlap Jet Helper (`T_f_7_jet_equiv_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
the normalized filtered inner equivalence `W_N = U_N exp(-B_old) ∈ 1 + F_{-1} ⊗ A_N`,
invariance of principal symbols and `mod F_{-2}` under `Ad(W_N)`, and the Leibniz-ODE
parameter-jet conjugation identity for Stage-1 modularity of Proposition F.7.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-1 helper statement for Proposition F.7: normalized filtered inner equivalence `W_N`,
principal/`𝒰₁` invariance under `Ad(W_N)`, and the Leibniz-ODE overlap jet identity. -/
def T_f_7_jet_equiv_v1 : Prop :=
  -- (1) Normalized filtered inner equivalence `W_N = f4FiniteEquivUnit N U_an B_old`:
  (∀ (N : ℕ) (U : Set F1PhasePt) (U_an X_an B_old : F1JetSym N),
      IsOpen U → f1IsConic U →
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_an)) →
      f1JetInIdeal N U X_an →
      f1JetEqOn N U (f1JetAdjoint N 1 X_an) (f1JetNeg N X_an) →
      f1JetEqOn N U (f1JetExp N X_an) U_an →
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B_old)) →
      f1JetInIdeal N U B_old →
      f1JetEqOn N U (f1JetAdjoint N 1 B_old) (f1JetNeg N B_old) →
      (∀ s : Fin 3, ∀ q ∈ U,
        let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
        f1JetPrincipal N 0 (f1JetAd N (N : ℤ) 0 U_an (f1JetAdjoint N (N : ℤ) U_an) Ys) q =
          f1JetPrincipal N 0
            (f1JetAd N (N : ℤ) 0 (f1JetExp N B_old) (f1JetExp N (f1JetNeg N B_old)) Ys) q) →
      let W : F1JetSym N := f4FiniteEquivUnit N U_an B_old
      (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W)) ∧
      f1JetIsNormalizedUnit N U W ∧
      f1JetIsUnitary N 0 U W ∧
      f1JetEqOn N U (f1JetProd N 0 (N : ℤ) W (f1JetExp N B_old)) U_an ∧
      f1JetEqOn N U (f1JetProd N (N : ℤ) 0 (f1JetExp N (f1JetNeg N B_old)) (f1JetAdjoint N 0 W))
        (f1JetAdjoint N (N : ℤ) U_an)) ∧
  -- (2) Principal-symbol and `mod F_{-2}` invariance under `Ad(W)` for unitary normalized `W`:
  (∀ (N : ℕ) (U : Set F1PhasePt) (W : F1JetSym N),
      IsOpen U → f1IsConic U →
      (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W)) →
      f1JetIsNormalizedUnit N U W →
      f1JetIsUnitary N 0 U W →
      (∀ (m : ℤ) (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r Q)) →
        ∀ q ∈ U, f1JetPrincipal N m (f1JetAd N 0 m W (f1JetAdjoint N 0 W) Q) q = f1JetPrincipal N m Q q) ∧
      (∀ (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r Q)) →
        ∀ k ≤ N, f1ModFNeg2 U (f1JetCoeff N k (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q)) (f1JetCoeff N k Q))) ∧
  -- (3) Leibniz-ODE overlap parameter-jet identity:
  (∀ (N : ℕ) (R_a : ℝ) (D_src D_tgt : Set F1PhasePt)
      (φ0 : F1ZSym → F1ZSym) (E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (B : ℂ → F1ZSym) (φ_an : ℂ → ℤ → F1ZSym → F1ZSym) (m : ℤ) (Q : ℂ → F1ZSym),
      0 < R_a → IsOpen D_src → IsOpen D_tgt → f1IsConic D_tgt →
      f1IsLocalOpMap D_src D_tgt φ0 E0 →
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) D_tgt B →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn D_tgt (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
      (∀ Q' : ℂ → F1ZSym,
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q' →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) D_tgt (fun a => φ_an a m (Q' a)) ∧
        f1ZEqOn D_tgt (φ_an 0 m (Q' 0)) (φ0 (Q' 0)) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
          HasDerivAt (fun τ => φ_an τ m (Q' τ) d q.1 q.2)
            (f1ZComm 1 m (B a) (φ_an a m (Q' a)) d q.1 q.2 +
              φ_an a m (fun e y p => deriv (fun τ => Q' τ e y p) a) d q.1 q.2) a)) →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q →
      let b : ℕ → F1ZSym := fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
      let U1 : F1JetSym N := f4FiniteFundUnit N b
      f1JetEqOn N D_tgt (f4ParamJet N 0 (fun a => φ_an a m (Q a)))
        (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1)
          (f1JetExtend N φ0 (f4ParamJet N 0 Q))))

end ProjectiveTwistorEinsteinGerms.Cards
