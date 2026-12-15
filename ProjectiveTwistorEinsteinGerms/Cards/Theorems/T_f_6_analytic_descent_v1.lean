module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.6 (Analytic Relative Coherent Operator Descent) (`T_f_6_analytic_descent_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Clauses (1)–(2) of Theorem F.6 (Appendix F.7, manuscript lines 4089–4132):
analytic relative coherent operator descent from any bounded holomorphic family of corrected
contact overlaps on an acyclic strictly-shrinking parent hierarchy containing amplitude `a = 1`,
with full edge-transport exports, direct Proposition 5.7 calibrated affine transport on `𝒰₁`,
and an explicitly bounded nontrivial 3-chart (`Fin 3`) witness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Theorem F.6: analytic relative coherent operator descent including amplitude `1`,
and a concrete explicitly bounded nontrivial 3-chart witness. -/
def T_f_6_analytic_descent_v1 : Prop :=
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
          1 2 1 0 (f1ZCoordY 1) 0 q.1 q.2 ≠ q.1 1))

end ProjectiveTwistorEinsteinGerms.Cards
