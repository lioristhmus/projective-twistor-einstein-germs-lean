module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Appendix F.4 Fixed-Object Structured Quantization Uniqueness and
Proposition F.3 Supported Simple Point Objects on Complete Skies
(`T_f_3_fixed_quantization_and_sky_points_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.4 and Proposition F.3 (manuscript lines 3951–3984):

1. **Formal normalized inverse and Euler uniqueness (§F.4)**:
   Every formal-analytic normalized order-zero unit `P ∈ 1 + F_{-1}` admits a two-sided
   formal-analytic normalized inverse `f1NormUnitInv P ∈ 1 + F_{-1}`; any two normalized
   formal-analytic order-zero units inducing the same conjugation on the coordinate generators
   `y_0, y_1, y_2` agree identically on `U` by Euler's homogeneity identity.
2. **Structured local quantization uniqueness (§F.4, Polesello Theorem 3.3 / Kashiwara Theorem 2)**:
   Every sheaf-local structured quantization automorphism `ψ` on a conic open subset
   `U ⊆ f1ConicSector` (retaining order filtration `F_m`, full graded-symbol identification
   `σ_m(ψ P) = σ_m(P)`, algebra operations, and complex-linear formal adjoint with square
   and degree-zero duality coherences) is implemented on all formal-analytic symbols by a
   unique normalized unitary inner unit `P ∈ 1 + F_{-1}` (`P^* ∘ P = P ∘ P^* = 1`,
   `ψ(A) = P ∘ A ∘ P^*`), which acts trivially on the first negative-order unit sheaf `𝒰₁`.
3. **Structured quantization atlas gauge transport and non-vacuity (§F.4)**:
   Chartwise unitary normalized inner gauge changes `g_i ∈ 1 + F_{-1}` transport any
   structured quantization atlas `(φ, C, E)` to a coherent structured quantization atlas with
   the same filtration, full principal symbols `E`, formal adjoint coherences, and literal
   `𝒰₁`-torsor cochains; accompanied by a nontrivial unitary inner-automorphism witness.
4. **Complete-sky cone `𝒬̂ = 𝒪(-1,-1)^\times` 4-chart atlas and half-form pairing (Prop F.3)**:
   Exact 4-chart cover, bijections, transitions `(z₁, z₂, λ) ↦ (z₁⁻¹, z₂, z₁ λ)` and
   `(z₁, z₂⁻¹, z₂ λ)`, and trivial pairing `𝓛|_Q ⊗ K_Q^{1/2} = 𝒪(1,1) ⊗ 𝒪(-1,-1) ≅ 𝒪(0,0)`.
5. **Homotopy sequence, path-connectedness, and explicit fiber-loop null-homotopy (Prop F.3)**:
   Surjectivity of `f1SkyConeBoundary : ℤ × ℤ → ℤ`, `(a, b) ↦ -a - b` (`eq:gg-op-sky-cone-homotopy`),
   path-connectedness of `𝒬̂`, and explicit continuous null-homotopy in `𝒬̂` of the fiber
   generator loop `t ↦ (exp(2πi t), 0, 0, 0)`.
6. **Unique rank-1 local system, `Aut ≅ ℂ^\times`, and calibrated framing rigidity (Prop F.3)**:
   Every flat rank-1 local system on the 8-chart simply-connected slit cover of `𝒬̂` is
   isomorphic to the trivial local system; the automorphism group is canonically `ℂ^\times`;
   fixing a nonzero vector at a calibrated cone lift (`f1CalibratedConePt`) leaves only `id`.
7. **D'Agnolo–Schapira Example 6.5 contrast on `ℂ^\times` (Prop F.3)**:
   On the punctured fiber `ℂ^\times` alone, the monodromy-`m` cocycle is trivial iff `m = 1`
   (in particular nontrivial for `m = -1`), showing the complete compact sky `Q = ℙ¹ × ℙ¹`
   and its cone `𝒬̂` are essential.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Appendix F.4 (fixed-object structured quantization uniqueness and canonical torsor
transport) and Proposition F.3 (complete-sky cone `𝒬̂ = 𝒪(-1,-1)^\times`, unique rank-1
local system, calibrated cone-point framing rigidity, and `ℂ^\times` contrast). -/
def T_f_3_fixed_quantization_and_sky_points_v1 : Prop :=
  -- (1) Formal normalized inverse and Euler uniqueness of normalized inner units (§F.4).
  (∀ (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsFormalAnalytic 0 U P → f1FirstUnitClass U P →
      f1ZIsFormalAnalytic 0 U (f1NormUnitInv P) ∧
      f1FirstUnitClass U (f1NormUnitInv P) ∧
      f1ZEqOn U (f1ZProd 0 0 P (f1NormUnitInv P)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (f1NormUnitInv P) P) f1ZOne) ∧
  (∀ (U : Set F1PhasePt) (P₁ P₂ : F1ZSym),
      f1ZIsFormalAnalytic 0 U P₁ → f1FirstUnitClass U P₁ →
      f1ZIsFormalAnalytic 0 U P₂ → f1FirstUnitClass U P₂ →
      (∀ i : Fin 3,
        f1ZEqOn U
          (f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1ZCoordY i)) (f1NormUnitInv P₁))
          (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂))) →
      f1ZEqOn U P₁ P₂) ∧
  -- (2) Structured local quantization uniqueness (§F.4): unique unitary normalized inner unit P
  --     implementing any sheaf-local structured quantization automorphism ψ on all symbols,
  --     acting trivially on 𝒰₁ (modulo F_{-2}).
  (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V → f1IsStructuredLocalAuto V ψ) →
      ∃ P : F1ZSym,
        f1ZIsFormalAnalytic 0 U P ∧
        f1FirstUnitClass U P ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
        f1ZEqOn U (f1ZAdjoint 0 P) (f1NormUnitInv P) ∧
        (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
          f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P))) ∧
        (∀ P' : F1ZSym,
          f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
          (∀ i : Fin 3,
            f1ZEqOn U (ψ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
          f1ZEqOn U P' P) ∧
        (∀ G : F1ZSym, f1ZIsFormalAnalytic 0 U G → f1FirstUnitClass U G →
          f1ModFNeg2 U (ψ G) G)) ∧
  -- (3) Structured quantization atlas transport under chartwise unitary normalized inner units
  --     (preserving filtration, full principal symbols E, formal adjoint, coherence, and 𝒰₁-cochains),
  --     plus a nontrivial structured local automorphism witness on f1ConicSector.
  (∀ (ι : Type)
      (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
      (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
      (E : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (g : ι → F1ZSym),
      f1IsStructuredQuantization U O O3 O4 φ C E →
      (∀ i,
        f1ZIsAnalytic 0 (U i) (g i) ∧
        f1FirstUnitClass (U i) (g i) ∧
        f1ZEqOn (U i) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne ∧
        f1ZEqOn (U i) (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (g i))) f1ZOne) →
      let φ' : ι → ι → ℤ → F1ZSym → F1ZSym := fun i j m P =>
        f1ZProd m 0
          (f1ZProd 0 m (g i)
            (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j))))
          (f1ZAdjoint 0 (g i))
      let C' : ι → ι → ι → F1ZSym := fun i j k =>
        f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))
      (∀ i j m m' P, m ≤ m' → f1ZIsAnalytic m (U j) P →
        f1ZEqOn (O i j) (φ' i j m' P) (φ' i j m P)) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        f1ZIsAnalytic m (O i j) (φ' i j m P) ∧
        (∀ q ∈ O i j, f1Principal m (φ' i j m P) q = E i j (f1Principal m P) q) ∧
        f1ZEqOn (O i j) (φ' i j m (f1ZAdjoint m P)) (f1ZAdjoint m (φ' i j m P))) ∧
      (∀ i j m n P Q, f1ZIsAnalytic m (U j) P → f1ZIsAnalytic n (U j) Q →
        f1ZEqOn (O i j) (φ' i j (m + n) (f1ZProd m n P Q))
          (f1ZProd m n (φ' i j m P) (φ' i j n Q))) ∧
      (∀ i j k,
        f1FirstUnitClass (O3 i j k) (C' i j k) ∧
        f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C' i j k)) (C' i j k)) f1ZOne ∧
        f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C' i j k) (f1ZAdjoint 0 (C' i j k))) f1ZOne ∧
        f1ModFNeg2 (O3 i j k) (C' i j k) (C i j k)) ∧
      (∀ i j k m P, f1ZIsAnalytic m (U k) P →
        f1ZEqOn (O3 i j k) (φ' i j m (φ' j k m P))
          (f1ZProd m 0 (f1ZProd 0 m (C' i j k) (φ' i k m P)) (f1ZAdjoint 0 (C' i j k)))) ∧
      (∀ i j k l,
        f1ZEqOn (O4 i j k l)
          (f1ZProd 0 0 (C' i j k) (C' i k l))
          (f1ZProd 0 0 (φ' i j 0 (C' j k l)) (C' i j l))) ∧
      (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        f1ModFNeg2 (O i j) (φ' i j 0 G) (φ i j G))) ∧
  (∃ (ψ : F1ZSym → F1ZSym),
      (∀ V : Set F1PhasePt, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V ψ) ∧
      ∃ q ∈ f1ConicSector, ψ (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0) ∧
  -- (4) Proposition F.3: Complete-sky cone 𝒬̂ = 𝒪(-1,-1)^\times 4-chart atlas, transitions,
  --     and half-canonical root pairing 𝓛|_Q ⊗ K_Q^{1/2} ≅ 𝒪(0, 0).
  ((∀ x ∈ f1SkyConeSet, ∃ σ : P1P1Chart, x ∈ f1SkyConeChartDom σ) ∧
   (∀ σ : P1P1Chart, ∀ x ∈ f1SkyConeChartDom σ,
      (f1SkyConeChartCoord σ x).2.2 ≠ 0 ∧
      f1SkyConeChartInv σ (f1SkyConeChartCoord σ x) = x) ∧
   (∀ σ : P1P1Chart, ∀ w : ℂ × ℂ × ℂ, w.2.2 ≠ 0 →
      f1SkyConeChartInv σ w ∈ f1SkyConeChartDom σ ∧
      f1SkyConeChartCoord σ (f1SkyConeChartInv σ w) = w) ∧
   (∀ σ τ : P1P1Chart, ∀ x ∈ f1SkyConeChartDom σ ∩ f1SkyConeChartDom τ,
      f1SkyConeChartCoord τ x = f1SkyConeTrans σ τ (f1SkyConeChartCoord σ x)) ∧
   (∀ z₁ z₂ lam : ℂ,
      f1SkyConeTrans (false, false) (true, false) (z₁, z₂, lam) = (z₁⁻¹, z₂, z₁ * lam) ∧
      f1SkyConeTrans (false, false) (false, true) (z₁, z₂, lam) = (z₁, z₂⁻¹, z₂ * lam)) ∧
   (∀ (l r : Bool → Bool → ℂ × ℂ → ℂ),
      f1IsSkyLineRootPair l r → IsP1P1Section 0 0 (fun a b p => l a b p * r a b p)) ∧
   (∀ (σ τ : P1P1Chart) (z₁ z₂ lam : ℂ),
      (σ.1 ≠ τ.1 → z₁ ≠ 0) → (σ.2 ≠ τ.2 → z₂ ≠ 0) →
      p1p1Mult 1 1 σ τ (z₁, z₂) * p1p1Mult (-1) (-1) σ τ (z₁, z₂) = 1 ∧
      (f1SkyConeTrans σ τ (z₁, z₂, lam)).2.2 = p1p1Mult 1 1 σ τ (z₁, z₂) * lam)) ∧
  -- (5) Proposition F.3: Homotopy boundary map π₂(Q) = ℤ² → π₁(ℂ^\times) = ℤ surjectivity,
  --     path-connectedness of 𝒬̂, and explicit null-homotopy of the fiber loop in 𝒬̂.
  ((∀ p q : ℤ × ℤ, f1SkyConeBoundary (p + q) = f1SkyConeBoundary p + f1SkyConeBoundary q) ∧
   (∀ n : ℤ, ∃ p : ℤ × ℤ, f1SkyConeBoundary p = n) ∧
   (∀ x ∈ f1SkyConeSet, ∀ y ∈ f1SkyConeSet,
      ∃ γ : ℝ → F1QuadricPt,
        Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SkyConeSet) ∧
   (∃ H : ℝ × ℝ → F1QuadricPt,
      Continuous H ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ∈ f1SkyConeSet) ∧
      (∀ t : ℝ, H (0, t) = (Complex.exp (2 * Real.pi * Complex.I * t), 0, 0, 0)) ∧
      (∀ t : ℝ, H (1, t) = (0, 0, 1, 0)) ∧
      (∀ s : ℝ, H (s, 0) = H (s, 1)))) ∧
  -- (6) Proposition F.3: Unique isomorphism class of rank-1 local systems on 𝒬̂,
  --     automorphism group ℂ^\times, and calibrated cone-point framing rigidity.
  ((∀ x ∈ f1SkyConeSet, ∃ I : F1ConeCoverIdx, x ∈ f1SkyConeSlitDom I) ∧
   f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) ∧
   f1IsConeLocalSystem f1TrivialConeLocalSystem ∧
   (∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystem g →
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h) ∧
   (∀ g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystem g₁ → f1IsConeLocalSystem g₂ →
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso g₁ g₂ h) ∧
   (∀ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
      ∃! c : ℂ, c ≠ 0 ∧ ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h I x = c) ∧
   (∀ c : ℂ, c ≠ 0 →
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem (fun _ _ => c)) ∧
   (∀ (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ)
      (h : F1ConeCoverIdx → F1QuadricPt → ℂ),
      q₀ ∈ f1SkyConeSlitDom I₀ →
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
      f1PreservesConeFrame I₀ q₀ v₀ h →
      ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h I x = 1)) ∧
  -- (7) Proposition F.3: D'Agnolo–Schapira Example 6.5 contrast on the punctured fiber ℂ^\times.
  ((∀ m : ℂ, m ≠ 0 → (f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle m) ↔ m = 1)) ∧
   ¬ f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle (-1)))

end ProjectiveTwistorEinsteinGerms.Cards
