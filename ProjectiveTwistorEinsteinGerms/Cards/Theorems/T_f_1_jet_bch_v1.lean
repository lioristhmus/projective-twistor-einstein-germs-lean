module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Finite-Amplitude `JetAlgebra N` Operator Algebra and Baker–Campbell–Hausdorff (`T_f_1_jet_bch_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
the finite-amplitude `F1JetSym N` operator algebra, exponentials `f1JetExp N`, adjoint action
`Ad(exp B) = exp(ad B)`, Baker–Campbell–Hausdorff existence and exponential injectivity on
`ε F_1 ⊗ A_N`, and homomorphism laws for `f1JetExtend N` and `f1JetTrunc N`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Finite-amplitude `F1JetSym N` operator algebra, exponentials, Duhamel-ODE BCH,
and extension/truncation homomorphism laws. -/
def T_f_1_jet_bch_v1 : Prop :=
  -- (1) `f1JetProd` and `f1JetAdjoint` algebraic & analytic laws.
  ((∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → ∀ (m n : ℤ) (P P' Q Q' : F1JetSym N),
      f1JetEqOn N U P P' → f1JetEqOn N U Q Q' →
        f1JetEqOn N U (f1JetProd N m n P Q) (f1JetProd N m n P' Q')) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → ∀ (m m' n n' : ℤ), m ≤ m' → n ≤ n' →
      ∀ (P Q : F1JetSym N),
        (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
        (∀ r ≤ N, f1ZIsAnalytic n U (f1JetCoeff N r Q)) →
        f1JetEqOn N U (f1JetProd N m' n' P Q) (f1JetProd N m n P Q)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m n l : ℤ) (P Q R : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
      (∀ r ≤ N, f1ZIsAnalytic n U (f1JetCoeff N r Q)) →
      (∀ r ≤ N, f1ZIsAnalytic l U (f1JetCoeff N r R)) →
        f1JetEqOn N U (f1JetProd N (m + n) l (f1JetProd N m n P Q) R)
          (f1JetProd N m (n + l) P (f1JetProd N n l Q R))) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m : ℤ) (P : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
        f1JetEqOn N U (f1JetProd N 0 m (f1JetOne N) P) P) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m : ℤ) (P : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
        f1JetEqOn N U (f1JetProd N m 0 P (f1JetOne N)) P) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m n : ℤ) (Q : F1JetSym N),
      f1JetEqOn N U (f1JetProd N m n (fun _ _ _ => 0) Q) (fun _ _ _ => 0)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m n : ℤ) (P Q : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
      (∀ r ≤ N, f1ZIsAnalytic n U (f1JetCoeff N r Q)) →
        f1JetEqOn N U (f1JetAdjoint N (m + n) (f1JetProd N m n P Q))
          (f1JetProd N n m (f1JetAdjoint N n Q) (f1JetAdjoint N m P))) ∧
   (∀ (N : ℕ) (m n : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (P Q : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
      (∀ r ≤ N, f1ZIsAnalytic n U (f1JetCoeff N r Q)) →
        ∀ r ≤ N, f1ZIsAnalytic (m + n) U (f1JetCoeff N r (f1JetProd N m n P Q))) ∧
   (∀ (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
        ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r (f1JetAdjoint N m P))) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      ∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r (f1JetOne N))) ∧
   (∀ (ι : Type) (s : Finset ι) (N : ℕ) (m : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      ∀ (F : ι → F1JetSym N), (∀ a ∈ s, ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r (F a))) →
        ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r (fun d y p => ∑ a ∈ s, F a d y p)))) ∧
  -- (2) `f1JetPow` and `f1JetExp` laws.
  ((∀ (N : ℕ) (m : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
      ∀ j : ℕ,
        (∀ r ≤ N, f1ZIsAnalytic (j * m) U (f1JetCoeff N r (f1JetPow N m B j))) ∧
        ∀ r < j, r ≤ N → f1ZEqOn U (f1JetCoeff N r (f1JetPow N m B j)) f1ZZero) ∧
   (∀ (N : ℕ) (m : ℤ), 0 ≤ m → ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
      ∀ a b : ℕ,
        f1JetEqOn N U (f1JetProd N (a * m) (b * m) (f1JetPow N m B a) (f1JetPow N m B b))
          (f1JetPow N m B (a + b))) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
        ∀ r ≤ N, f1ZIsAnalytic N U (f1JetCoeff N r (f1JetExp N B))) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
        f1JetEqOn N U (f1JetProd N N N (f1JetExp N B) (f1JetExp N (f1JetNeg N B))) (f1JetOne N)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
        f1JetEqOn N U (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetExp N B)) (f1JetOne N)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
        f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N B)) (f1JetExp N (f1JetAdjoint N 1 B)))) ∧
  -- (3) Adjoint action `Ad(exp B) = exp(ad B)`, Baker–Campbell–Hausdorff, and injectivity of `exp`.
  ((∀ (N : ℕ) (m : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B P : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
      (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)) →
      let adB : F1JetSym N → F1JetSym N := fun X => f1JetSub N (f1JetProd N 1 m B X) (f1JetProd N m 1 X B)
      (∀ k : ℕ,
        (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r (adB^[k] P))) ∧
        (∀ r < k, r ≤ N → f1ZEqOn U (f1JetCoeff N r (adB^[k] P)) f1ZZero) ∧
        (∀ q ∈ U, f1JetPrincipal N m (adB^[k] P) q =
          (f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) q)) ∧
      f1JetEqOn N U
        (f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P)
        (fun d y p => ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ • adB^[k] P d y p)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (X Y : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X)) → f1JetInIdeal N U X →
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r Y)) → f1JetInIdeal N U Y →
      ∃ W : F1JetSym N,
        (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r W)) ∧
        f1JetInIdeal N U W ∧
        f1JetEqOn N U (f1JetExp N W) (f1JetProd N N N (f1JetExp N X) (f1JetExp N Y))) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (A B : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r A)) → f1JetInIdeal N U A →
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) → f1JetInIdeal N U B →
      f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) → f1JetEqOn N U A B)) ∧
  -- (4) `f1JetExtend` and `f1JetTrunc` homomorphism laws.
  ((∀ (N : ℕ) (D_src D_tgt : Set F1PhasePt) (φ0 : F1ZSym → F1ZSym)
      (E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      f1IsLocalOpMap D_src D_tgt φ0 E0 →
      (∀ P Q : F1JetSym N, f1JetEqOn N D_src P Q →
        f1JetEqOn N D_tgt (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q)) ∧
      (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
        ∀ r ≤ N, f1ZIsAnalytic m D_tgt (f1JetCoeff N r (f1JetExtend N φ0 P))) ∧
      (∀ P : F1JetSym N, f1JetInIdeal N D_src P → f1JetInIdeal N D_tgt (f1JetExtend N φ0 P)) ∧
      f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetOne N)) (f1JetOne N) ∧
      (∀ P : F1JetSym N,
        f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetNeg N P)) (f1JetNeg N (f1JetExtend N φ0 P))) ∧
      (∀ (m n : ℤ) (P Q : F1JetSym N),
        (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
        (∀ r ≤ N, f1ZIsAnalytic n D_src (f1JetCoeff N r Q)) →
        f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetProd N m n P Q))
          (f1JetProd N m n (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q))) ∧
      (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
        f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetAdjoint N m P))
          (f1JetAdjoint N m (f1JetExtend N φ0 P))) ∧
      (∀ B : F1JetSym N, (∀ r ≤ N, f1ZIsAnalytic 1 D_src (f1JetCoeff N r B)) → f1JetInIdeal N D_src B →
        f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetExp N B))
          (f1JetExp N (f1JetExtend N φ0 B))) ∧
      (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
        ∀ q ∈ D_tgt, f1JetPrincipal N m (f1JetExtend N φ0 P) q =
          f1JetExtendScalar N E0 (f1JetPrincipal N m P) q)) ∧
   (∀ (N : ℕ) (P : F1JetSym (N + 1)), f1JetTrunc N (f1JetNeg (N + 1) P) = f1JetNeg N (f1JetTrunc N P)) ∧
   (∀ (N : ℕ) (φ0 : F1ZSym → F1ZSym) (P : F1JetSym (N + 1)),
      f1JetTrunc N (f1JetExtend (N + 1) φ0 P) = f1JetExtend N φ0 (f1JetTrunc N P)) ∧
   (∀ (N : ℕ) (m n : ℤ) (P Q : F1JetSym (N + 1)),
      f1JetTrunc N (f1JetProd (N + 1) m n P Q) = f1JetProd N m n (f1JetTrunc N P) (f1JetTrunc N Q)) ∧
   (∀ (N : ℕ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (B : F1JetSym (N + 1)),
      (∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r B)) → f1JetInIdeal (N + 1) U B →
        f1JetEqOn N U (f1JetTrunc N (f1JetExp (N + 1) B)) (f1JetExp N (f1JetTrunc N B))))

end ProjectiveTwistorEinsteinGerms.Cards
