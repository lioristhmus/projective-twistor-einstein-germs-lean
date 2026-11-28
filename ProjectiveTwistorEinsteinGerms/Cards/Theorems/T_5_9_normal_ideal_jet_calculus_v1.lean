module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Proposition 5.9 Block I-D Helper Card: Normal-Ideal & Jet Calculus Toolkit

Pure statement card (zero `T_*` / `C_*` imports) providing the reusable ideal/jet infrastructure
shared by Block I-D cards `D2`, `D3`, and `D4`:
1. Exact characterization of `k5LocIdeal S U m` for holomorphic functions via vanishing of iterated
   coordinate partial derivatives along `{x | ∀ i ∈ S, x i = 0}` (multivariable complex Hadamard
   division).
2. Preservation of `k5LocIdeal S U m` under locally uniformly convergent series of holomorphic
   functions.
3. General normal-part vanishing: if `h i j k ∈ k5Ideal (ft13TripleTube δ R i j k) d` for a bounded
   differentiable K5 3-cochain `h`, then `ft13NormalPart m h σ τ υ q = 0` for all `m < d`.
4. Homogeneous polynomial evaluation: if `P z ∈ d5Hom m` has analytic coefficients on open `U` and
   `y z α ∈ k5Ideal U 1` for each `α : Index`, then `z ↦ eval (y z) (P z)` lies in `k5Ideal U m`.
5. Monotonicity of `k5LocIdeal S U` in the exponent `m ≤ n`.
6. Bridge between `iteratedFDeriv ℂ m f x` on standard basis vectors and iterated `k5PD`, and
   vanishing of `iteratedFDeriv ℂ m f x` (`m ≤ k`) on `{x | ∀ i ∈ S, x i = 0}` for
   `f ∈ k5LocIdeal S U (k + 1)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Shared multivariable normal-ideal and jet-calculus toolkit for Block I-D (`D2`–`D4`). -/
def T_5_9_normal_ideal_jet_calculus_v1 : Prop :=
  -- (1) Multivariable complex Hadamard characterization of `k5LocIdeal S U m`
  (∀ (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ (m : ℕ) (f : (Fin d → ℂ) → ℂ), AnalyticOnNhd ℂ f U →
      (f ∈ k5LocIdeal S U m ↔
        ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ l : List (Fin d), l.length < m →
          (∀ i ∈ l, i ∈ S) → l.foldr k5PD f x = 0)) ∧
  -- (2) Locally uniform holomorphic series preserves `k5LocIdeal S U m`
  (∀ (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ (m : ℕ) (f : ℕ → (Fin d → ℂ) → ℂ),
      (∀ n, f n ∈ k5LocIdeal S U m) →
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ y ∈ Metric.ball x ε, ‖f n y‖ ≤ u n) →
      (fun y => ∑' n, f n y) ∈ k5LocIdeal S U m) ∧
  -- (3) General `ft13NormalPart` vanishing below degree `d`
  (∀ {δ R M : ℝ}, 0 < δ → 1 < R → 0 ≤ M →
    ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (d : ℕ),
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) →
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) →
    (∀ i j k, h i j k ∈ k5Ideal (ft13TripleTube δ R i j k) d) →
    ∀ (σ τ υ : P1P1Chart) {q : ℂ × ℂ}, q ∈ p1p1Overlap3 R σ τ υ →
      ∀ {m : ℕ}, m < d → ft13NormalPart m h σ τ υ q = 0) ∧
  -- (4) Homogeneous polynomial `d5Hom m` evaluated at `k5Ideal U 1` coordinates lies in `k5Ideal U m`
  (∀ (U : Set P9Pt), IsOpen U → ∀ (m : ℕ) (P : P9Pt → D5Poly) (y : P9Pt → Index → ℂ),
    (∀ z ∈ U, P z ∈ d5Hom m) →
    (∀ e : Index →₀ ℕ, AnalyticOnNhd ℂ (fun z => (P z).coeff e) U) →
    (∀ α : Index, (fun z => y z α) ∈ k5Ideal U 1) →
    (fun z => eval (y z) (P z)) ∈ k5Ideal U m) ∧
  -- (5) Monotonicity of `k5LocIdeal S U` in the ideal power
  (∀ (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ {m n : ℕ} (f : (Fin d → ℂ) → ℂ), m ≤ n →
      f ∈ k5LocIdeal S U n → f ∈ k5LocIdeal S U m) ∧
  -- (6) `iteratedFDeriv` on standard basis tuples equals iterated `k5PD`
  (∀ (d : ℕ) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ (f : (Fin d → ℂ) → ℂ), AnalyticOnNhd ℂ f U →
    ∀ (m : ℕ) (x : Fin d → ℂ), x ∈ U → ∀ (v : Fin m → Fin d),
      iteratedFDeriv ℂ m f x (fun r => Pi.single (v r) (1 : ℂ)) =
        (List.ofFn v).foldr k5PD f x) ∧
  -- (7) `k5LocIdeal S U (k + 1)` implies full `iteratedFDeriv ℂ m f x = 0` for `m ≤ k` on `{x_S = 0}`
  (∀ (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ (k : ℕ) (f : (Fin d → ℂ) → ℂ), f ∈ k5LocIdeal S U (k + 1) →
    ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ m ≤ k, iteratedFDeriv ℂ m f x = 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
