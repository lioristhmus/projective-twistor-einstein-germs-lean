module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.6 (Analytic Relative Coherent Descent) and
Proposition F.7 (Comparison with the Auxiliary Finite Operators)
(`T_f_6_analytic_descent_and_finite_comp_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.7–F.8 (Theorem F.6 & Proposition F.7, manuscript lines 4089–4152), together with
Clause (6) directly wiring Theorem F.6's analytic descent `(φ, B_act, C)` into Proposition F.7
Clause (4) with zero adapters.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Theorem F.6 (analytic relative coherent operator descent including amplitude `1`),
Proposition F.7 (normalized filtered inner equivalence with Theorem F.1 over `A_N`),
and direct zero-adapter wiring of Theorem F.6 into Proposition F.7. -/
def T_f_6_analytic_descent_and_finite_comp_v1 : Prop :=
  -- (1) Theorem F.6: Analytic relative coherent operator descent from any bounded holomorphic
  --     contact overlap family containing amplitude 1 (loose-coupled for T_9_10).
  (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt)
      (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym)
      (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun i j a μ =>
        f1OfDrop 1 (f1SkewLift (H i j a μ))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j a μ =>
        f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ)
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
      let B_act : ι → ι → ℂ → E → F1ZSym := fun i j a μ =>
        f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ)
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
      let E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i j a μ =>
        f4OrientedClassicalAction isFwd E0
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
      let D_tr : ι → ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j k a μ m =>
        f4TripleAuto (φ i j a μ m) (φ j k a μ m) (φ k i a μ m)
      let R_tr : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ =>
        f4TripleGen (φ i j a μ 1) (φ j k a μ 1) (φ k i a μ 1)
          (B_act i j a μ) (B_act j k a μ) (B_act i k a μ)
      let C : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ =>
        f4NegUnitZ (fun τ => R_tr i j k τ μ) a
      -- (1a) Literal reverse orientation and reverse generator (eq:gg-op-analytic-inverse-generator)
      --      on parent overlaps `O_par i j` (hence also on `O i j ⊆ O_par i j`).
      (∀ i j,
        f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O_par i j)
          (fun x : ℂ × E => B_act i j x.1 x.2) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_act i j a μ)) (f1ZSmul (-1) (B_act i j a μ))) ∧
        (i ≠ j → isFwd i j = true → ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
          B_act j i a μ = f4ReverseGen (φ j i a μ 1) (B_act i j a μ))) ∧
      -- (1b) Triple generator R_{ijk} has order ≤ -1, is skew-adjoint, and drives D_{ijk}
      --      (eq:gg-op-analytic-triple-generator).
      (∀ i j k,
        f4FamilyIsAnalytic (-1) (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O3 i j k)
          (fun x : ℂ × E => R_tr i j k x.1 x.2) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
          f1ZEqOn (O3 i j k) (f1ZAdjoint (-1) (R_tr i j k a μ))
            (f1ZSmul (-1) (R_tr i j k a μ))) ∧
        (∀ m : ℤ, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ P : F1ZSym,
          f1ZIsAnalytic m (U i) P →
          (∀ q ∈ O3 i j k, f1Principal m (D_tr i j k a μ m P) q = f1Principal m P q) ∧
          (∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
            HasDerivAt (fun τ => D_tr i j k τ μ m P d q.1 q.2)
              (f1ZComm (-1) m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2) a))) ∧
      -- (1c) Full analytic relative coherent operator descent including amplitude a = 1
      --      (exporting joint analyticity, Leibniz ODEs, and algebra-map properties on every level).
      ((1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧
        f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl) ∧
      -- (1d) Exact induced action on 𝒰₁ and direct Proposition 5.7 calibrated affine transport.
      (∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym,
        f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧
        ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q) ∧
      (∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        ∀ (Φ_c : P9Pt → P9Pt) (c_c : P9Pt → ℂˣ) (a_c τ_j : P9Pt → ℂ) (G H_g : F1ZSym),
        (∀ f : F1PhasePt → ℂ, ∀ q ∈ O i j,
          E_cl i j a μ f q = f (f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q)) →
        (∀ q ∈ O i j, f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q ∈ U j) →
        f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        (∀ z ∈ U j, f1UnitLog G z = f1InvHomLift τ_j z) →
        f1ZIsAnalytic 0 (O i j) H_g → f1FirstUnitClass (O i j) H_g →
        (∀ z ∈ O i j, f1UnitLog H_g z = f1InvHomLift a_c z) →
        f1FirstUnitClass (O i j) (f1ZProd 0 0 H_g (φ i j a μ 0 G)) ∧
        ∀ q ∈ O i j,
          f1UnitLog (φ i j a μ 0 G) q =
            (q.2 0)⁻¹ * ((c_c (f1PhaseToContact q) : ℂ) * τ_j (Φ_c (f1PhaseToContact q))) ∧
          f1UnitLog (f1ZProd 0 0 H_g (φ i j a μ 0 G)) q =
            f1InvHomLift
              (fun x => (p57AffineMap Φ_c (fun z => (c_c z)⁻¹) a_c (x, τ_j (Φ_c x))).2) q)) ∧
  -- (2) Non-vacuity witness for Theorem F.6: explicitly bounded 3-chart family (`Fin 3`) on
  --     genuinely bounded contact tubes (`‖f1PhaseToContact q k‖ < 60`) with `R_a = 2 > 1`,
  --     nonzero Hamiltonians, and nontrivial transport on multiple edges.
  (∃ (R_a : ℝ) (Ω_μ : Set ℂ) (isFwd : Fin 3 → Fin 3 → Bool)
      (U : Fin 3 → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : Fin 3 → Fin 3 → Set F1PhasePt)
      (O3_par O3 : Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt)
      (O4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt)
      (φ0 : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (E0 : Fin 3 → Fin 3 → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → ℂ)
      (Φ Ψ : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → F1PhasePt),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ ∧
      (∀ i, ∀ q ∈ U i, ∀ k : Fin 5, ‖f1PhaseToContact q k‖ < 60) ∧
      (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧ (1 : ℂ) ∈ Ω_μ ∧
      (∃ q ∈ O4 0 1 2 0,
        H 0 1 1 1 q ≠ 0 ∧
        f4OrientedOverlapMap isFwd φ0
          (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
          (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
          0 1 1 0 (f1ZCoordY 0) 0 q.1 q.2 ≠ q.1 0) ∧
      (∃ q ∈ O4 0 1 2 0,
        H 1 2 1 1 q ≠ 0 ∧
        f4OrientedOverlapMap isFwd φ0
          (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
          (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
          1 2 1 0 (f1ZCoordY 1) 0 q.1 q.2 ≠ q.1 1)) ∧
  -- (3) Proposition F.7 (Part 1): Finite fundamental unit U_N(t, ε) over A_N
  --     (eq:gg-op-finite-fundamental-unit), unitarity, finite Magnus logarithm in ε F_1 ⊗ A_N,
  --     and exact amplitude-jet agreement with analytic transport.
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
  -- (4) Proposition F.7 (Part 2): Normalized filtered inner equivalence W_N = U_N (U_N^{old})^{-1}
  --     in 1 + F_{-1} ⊗ A_N, conjugation, exact triple change law
  --     (eq:gg-op-analytic-finite-triple-change), and literal invariance of contact & 𝒰₁ tuples.
  (∀ (ι : Type) (N : ℕ) (R_a : ℝ)
      (U : ι → Set F1PhasePt) (O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (B_an : ι → ι → ℂ → F1ZSym)
      (φ_an : ι → ι → ℂ → ℤ → F1ZSym → F1ZSym)
      (C_an : ι → ι → ι → ℂ → F1ZSym)
      (B_old : ι → ι → F1JetSym N),
      0 < R_a → f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 →
      (∀ i, U i ⊆ f1ConicSector) →
      (∀ i j, IsOpen (O_par i j) ∧ f1IsConic (O_par i j) ∧ O_par i j ⊆ U i ∧ O i j ⊆ O_par i j) →
      (∀ i j k, IsOpen (O3_par i j k) ∧ f1IsConic (O3_par i j k) ∧
        O3_par i j k ⊆ O_par i j ∧ O3_par i j k ⊆ O_par i k ∧ O3 i j k ⊆ O3_par i j k) →
      (∀ i j, f1IsLocalOpMap (U j) (O_par i j) (φ0 i j) (E0 i j)) →
      (∀ i j k, f1IsLocalOpMap (O j k) (O3_par i j k) (φ0 i j) (E0 i j)) →
      (∀ i j k, f1IsLocalOpMap (O3_par j k i) (O3 i j k) (φ0 i j) (E0 i j)) →
      (∀ i j k m P, f1ZIsAnalytic m (O_par k i) P →
        f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k P)) (φ0 i k P)) →
      (∀ i j,
        f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) (O_par i j) (B_an i j) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_an i j a)) (f1ZSmul (-1) (B_an i j a)))) →
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 1 (O i j) (f1JetCoeff N r (B_old i j))) ∧
        f1JetInIdeal N (O i j) (B_old i j) ∧
        f1JetEqOn N (O i j) (f1JetAdjoint N 1 (B_old i j)) (f1JetNeg N (B_old i j))) →
      -- Analytic overlaps solve the generator ODE starting at φ0 along the strictly acyclic parent
      -- hierarchy `U → O`, `O_par → O`, `O → O3_par`, and Gevrey-1 Leibniz `O3_par → O3`, with
      -- coherent triple units `C_an` (`C_an 0 = 1`) matching `f4IsAnalyticRelativeDescent`.
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O i j) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O i j) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O i j,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j m P, f1ZIsAnalytic m (O_par j i) P →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O i j) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O i j) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O i j,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j k m P, f1ZIsAnalytic m (O j k) P →
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3_par i j k) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O3_par i j k) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3_par i j k,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j k m (Q : ℂ → F1ZSym),
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3_par j k i) Q →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k)
          (fun a => φ_an i j a m (Q a)) ∧
        f1ZEqOn (O3 i j k) (φ_an i j 0 m (Q 0)) (φ0 i j (Q 0)) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
          HasDerivAt (fun τ => φ_an i j τ m (Q τ) d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m (Q a)) d q.1 q.2 +
              φ_an i j a m (fun e y p => deriv (fun τ => Q τ e y p) a) d q.1 q.2) a)) →
      (∀ i j k,
        f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k) (C_an i j k) ∧
        f1ZEqOn (O3 i j k) (C_an i j k 0) f1ZOne ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1FirstUnitClass (O3 i j k) (C_an i j k a) ∧
          f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C_an i j k a)) (C_an i j k a)) f1ZOne ∧
          f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C_an i j k a) (f1ZAdjoint 0 (C_an i j k a))) f1ZOne) ∧
        (∀ m P, f1ZIsAnalytic m (O_par k i) P → ∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1ZEqOn (O3 i j k) (φ_an i j a m (φ_an j k a m P))
            (f1ZProd m 0 (f1ZProd 0 m (C_an i j k a) (φ_an i k a m P))
              (f1ZAdjoint 0 (C_an i j k a))))) →
      -- Same classical contact action over A_N and finite triple unit normalization for B_old.
      (∀ i j (s : Fin 3), ∀ q ∈ O i j,
        let b_ij : ℕ → F1ZSym := fun k d y p =>
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an i j a d y p) 0
        let U_ij : F1JetSym N := f4FiniteFundUnit N b_ij
        let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
        f1JetPrincipal N 0 (f1JetAd N N 0 U_ij (f1JetAdjoint N N U_ij) Ys) q =
          f1JetPrincipal N 0
            (f1JetAd N N 0 (f1JetExp N (B_old i j)) (f1JetExp N (f1JetNeg N (B_old i j))) Ys) q) →
      (∀ i j k,
        f1JetIsNormalizedUnit N (O3 i j k)
          (f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k))) →
      let b_an : ι → ι → ℕ → F1ZSym := fun i j k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an i j a d y p) 0
      let U_an : ι → ι → F1JetSym N := fun i j => f4FiniteFundUnit N (b_an i j)
      let W : ι → ι → F1JetSym N := fun i j => f4FiniteEquivUnit N (U_an i j) (B_old i j)
      let φ_old : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun i j =>
        f1FiniteOverlapMap N (φ0 i j) (B_old i j)
      let C_old : ι → ι → ι → F1JetSym N := fun i j k =>
        f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k)
      -- (4a) W_{ij} ∈ 1 + F_{-1} ⊗ A_N is normalized and unitary.
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
        f1JetIsNormalizedUnit N (O i j) (W i j) ∧
        f1JetIsUnitary N 0 (O i j) (W i j)) ∧
      -- (4b) Conjugation φ^{an}_{ij} = Ad(W_{ij}) φ^{old}_{ij} (mod ε^{N+1}).
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        f1JetEqOn N (O i j) (f4ParamJet N 0 (fun a => φ_an i j a m P))
          (f1JetAd N 0 m (W i j) (f1JetAdjoint N 0 (W i j)) (φ_old i j m P_const))) ∧
      -- (4c) Exact triple change law (eq:gg-op-analytic-finite-triple-change).
      (∀ i j k,
        f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => C_an i j k a))
          (f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k))) ∧
      -- (4d) Literal invariance of contact principal symbols and 𝒰₁ (calibrated affine cochains).
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        ∀ q ∈ O i j,
          f1JetPrincipal N m (f4ParamJet N 0 (fun a => φ_an i j a m P)) q =
            f1JetPrincipal N m (φ_old i j m P_const) q) ∧
      (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        let G_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then G else f1ZZero
        ∀ k ≤ N,
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ_an i j a 0 G)))
            (f1JetCoeff N k (φ_old i j 0 G_const)) ∧
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f1JetAd N 0 0 (W i j) (f1JetAdjoint N 0 (W i j)) G_const))
            (f1JetCoeff N k G_const))) ∧
  -- (5) Non-vacuity witness for Proposition F.7 with genuinely nontrivial W_2 ≠ 1 in 1 + F_{-1} ⊗ A_2.
  (∃ (B_an : ℂ → F1ZSym) (B_old : F1JetSym 2),
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) 2) f1ConicSector B_an ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 2,
        f1ZEqOn f1ConicSector (f1ZAdjoint 1 (B_an a)) (f1ZSmul (-1) (B_an a))) ∧
      (∀ r ≤ 2, f1ZIsAnalytic 1 f1ConicSector (f1JetCoeff 2 r B_old)) ∧
      f1JetInIdeal 2 f1ConicSector B_old ∧
      f1JetEqOn 2 f1ConicSector (f1JetAdjoint 2 1 B_old) (f1JetNeg 2 B_old) ∧
      let b : ℕ → F1ZSym := fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0
      let W : F1JetSym 2 := f4FiniteEquivUnit 2 (f4FiniteFundUnit 2 b) B_old
      f1JetIsNormalizedUnit 2 f1ConicSector W ∧
      f1JetIsUnitary 2 0 f1ConicSector W ∧
      ∃ q ∈ f1ConicSector, f1JetCoeff 2 2 W (-1) q.1 q.2 ≠ 0) ∧
  -- (6) Direct zero-adapter wiring of Theorem F.6 into Proposition F.7 Clause (4):
  --     for ANY bounded holomorphic contact overlap family `hFam`, fixed passive parameter
  --     `μ ∈ Ω_μ`, jet order `N`, and matching auxiliary finite generators `B_old`, the
  --     analytic descent `(φ, B_act, C)` produced by Theorem F.6 directly yields the unitary
  --     normalized inner equivalence `W_N ∈ 1 + F_{-1} ⊗ A_N`, conjugation, exact triple change
  --     law, and literal invariance of contact symbols and `𝒰₁`.
  (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (N : ℕ) (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt)
      (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym)
      (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
      (μ : E) (B_old : ι → ι → F1JetSym N),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      μ ∈ Ω_μ →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun i j a μ' =>
        f1OfDrop 1 (f1SkewLift (H i j a μ'))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j a μ' =>
        f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ')
          (fun u v τ => Φ u v τ μ') (fun u v τ => Ψ u v τ μ') i j a
      let B_act : ι → ι → ℂ → E → F1ZSym := fun i j a μ' =>
        f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ')
          (fun u v τ => Φ u v τ μ') (fun u v τ => Ψ u v τ μ') i j a
      let R_tr : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ' =>
        f4TripleGen (φ i j a μ' 1) (φ j k a μ' 1) (φ k i a μ' 1)
          (B_act i j a μ') (B_act j k a μ') (B_act i k a μ')
      let C : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ' =>
        f4NegUnitZ (fun τ => R_tr i j k τ μ') a
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 1 (O i j) (f1JetCoeff N r (B_old i j))) ∧
        f1JetInIdeal N (O i j) (B_old i j) ∧
        f1JetEqOn N (O i j) (f1JetAdjoint N 1 (B_old i j)) (f1JetNeg N (B_old i j))) →
      (∀ i j (s : Fin 3), ∀ q ∈ O i j,
        let b_ij : ℕ → F1ZSym := fun k d y p =>
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_act i j a μ d y p) 0
        let U_ij : F1JetSym N := f4FiniteFundUnit N b_ij
        let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
        f1JetPrincipal N 0 (f1JetAd N N 0 U_ij (f1JetAdjoint N N U_ij) Ys) q =
          f1JetPrincipal N 0
            (f1JetAd N N 0 (f1JetExp N (B_old i j)) (f1JetExp N (f1JetNeg N (B_old i j))) Ys) q) →
      (∀ i j k,
        f1JetIsNormalizedUnit N (O3 i j k)
          (f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k))) →
      let b_an : ι → ι → ℕ → F1ZSym := fun i j k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_act i j a μ d y p) 0
      let U_an : ι → ι → F1JetSym N := fun i j => f4FiniteFundUnit N (b_an i j)
      let W : ι → ι → F1JetSym N := fun i j => f4FiniteEquivUnit N (U_an i j) (B_old i j)
      let φ_old : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun i j =>
        f1FiniteOverlapMap N (φ0 i j) (B_old i j)
      let C_old : ι → ι → ι → F1JetSym N := fun i j k =>
        f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k)
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
        f1JetIsNormalizedUnit N (O i j) (W i j) ∧
        f1JetIsUnitary N 0 (O i j) (W i j)) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        f1JetEqOn N (O i j) (f4ParamJet N 0 (fun a => φ i j a μ m P))
          (f1JetAd N 0 m (W i j) (f1JetAdjoint N 0 (W i j)) (φ_old i j m P_const))) ∧
      (∀ i j k,
        f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => C i j k a μ))
          (f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k))) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        ∀ q ∈ O i j,
          f1JetPrincipal N m (f4ParamJet N 0 (fun a => φ i j a μ m P)) q =
            f1JetPrincipal N m (φ_old i j m P_const) q) ∧
      (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        let G_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then G else f1ZZero
        ∀ k ≤ N,
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ i j a μ 0 G)))
            (f1JetCoeff N k (φ_old i j 0 G_const)) ∧
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f1JetAd N 0 0 (W i j) (f1JetAdjoint N 0 (W i j)) G_const))
            (f1JetCoeff N k G_const)))

end ProjectiveTwistorEinsteinGerms.Cards
