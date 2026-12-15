module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Lemma F.8 (Relative Normalized Inner Comparisons) (`T_f_8_relative_normalized_inner_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.9 / Lemma F.8 (manuscript lines 4154–4217):

1. **Order drop `ord Δ_i ≤ -2` from self-adjointness and trivial graded action (L4172)**:
   For any structured local quantization automorphism `ψ` on conic open `U`, the coordinate
   differences `Δ_i = ψ(y_i) - y_i` are self-adjoint and satisfy `Δ_i ∈ F_{-2}`.
2. **Coefficient bound (`eq:gg-op-relative-inner-coefficient-bound`) and factorial/combinatorial
   budget (`eq:gg-op-relative-inner-factorial-budget`)**:
   `‖(p_i / α!) ∂_p^α Δ_{i,-l}‖ ≤ M_1 A^l l! C^k`, `(∏_m l_m!) K! ≤ (r + n)!`,
   `(r + n)! / n! ≤ r! 2^{r+n}`, and `C(r + n - 1, 2n - 1) ≤ 2^{r+n}`.
3. **Final Gevrey-1 factorial bound (`eq:gg-op-relative-inner-final-bound`, NO smallness condition)**:
   `‖P_{-r}‖ ≤ r! [4 D (1 + 4 M_1 D)]^r` uniformly across bounded families on fixed parents,
   and the same Gevrey-1 factorial bound for the formal adjoint / inverse `P^{-1} = P^*`.
4. **Full Lemma F.8 relative existence, uniqueness, unitarity, joint holomorphy, commutation
   with restrictions and finite parameter jets, and unique gluing across overlapping charts**:
   For any holomorphic family `ψ_μ` of sheaf-local structured quantization automorphisms on
   `Ω_μ × U` with jointly analytic coordinate differences `Δ_i(μ) = ψ_μ(y_i) - y_i`, the Euler
   recursion `P_μ = f1EulerInnerUnit (Δ μ)` produces the unique jointly holomorphic normalized
   unitary unit (`ord P_μ = 0`, `σ_0 P_μ = 1`, `P_μ^* P_μ = P_μ P_μ^* = 1`, `P_μ^{-1} = P_μ^*`,
   `ψ_μ = Ad P_μ`) with uniform Gevrey-1 estimates for both `P_μ` and `P_μ^{-1}`, commuting with
   spatial/parameter restrictions and finite parameter jets `f4ParamJet N`, and gluing uniquely
   across overlapping parameter/spatial charts, together with a concrete nontrivial witness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Lemma F.8: relative normalized inner comparisons, exact Euler-recursion Gevrey-1 estimates
for `P_μ` and `P_μ^{-1} = P_μ^*`, joint holomorphy, restriction/jet commutation, unique gluing,
and a nontrivial holomorphic family witness. -/
def T_f_8_relative_normalized_inner_v1 : Prop :=
  -- (1) Self-adjoint Δ_i = ψ(y_i) - y_i with trivial graded action has ord Δ_i ≤ -2.
  (∀ (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym),
      f1IsStructuredLocalAuto U ψ →
      ∀ i : Fin 3,
        let Δi : F1ZSym := f1ZSub (ψ (f1ZCoordY i)) (f1ZCoordY i)
        f1ZIsFormalAnalytic (-2) U Δi ∧ f1ZEqOn U (f1ZAdjoint (-2) Δi) Δi) ∧
  -- (2) Elementary factorial/combinatorial budget (eq:gg-op-relative-inner-factorial-budget)
  --     and coefficient bound (eq:gg-op-relative-inner-coefficient-bound).
  ((∀ (n r : ℕ) (l k : Fin n → ℕ),
      1 ≤ n → n ≤ r → (∀ i : Fin n, 2 ≤ l i) → (∑ i : Fin n, (l i + k i - 1)) = r →
      (∏ i : Fin n, ((l i).factorial : ℝ)) * ((∑ i : Fin n, k i).factorial : ℝ) ≤
        ((r + n).factorial : ℝ) ∧
      ((r + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) ∧
      ((r + n - 1).choose (2 * n - 1) : ℝ) ≤ (2 : ℝ) ^ (r + n)) ∧
   (∀ (U K : Set F1PhasePt) (Δ : Fin 3 → F1DropSym) (rP M A R_p : ℝ),
      IsOpen U → 0 < rP → 0 ≤ M → 0 < A → 0 ≤ R_p →
      f4Thicken K 0 rP ⊆ U →
      (∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1Piece (Δ i) l') U) →
      (∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken K 0 rP,
        ‖Δ i l' z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) →
      (∀ q ∈ K, ∀ i : Fin 3, ‖q.2 i‖ ≤ R_p) →
      ∀ (l' k : ℕ), ∀ q ∈ K,
        (∑ i : Fin 3,
          ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
            ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖) ≤
          (3 * M * R_p) * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (3 / rP) ^ k)) ∧
  -- (3) Final Gevrey-1 factorial bound for P_μ (eq:gg-op-relative-inner-final-bound, NO smallness)
  --     and Gevrey-1 factorial bound for the formal adjoint / inverse P_μ^{-1} = P_μ^*.
  ((∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (Δ : ι → Fin 3 → F1ZSym)
      (δ rP M A R_p : ℝ),
      IsOpen U → 0 < δ → 0 < rP → 0 ≤ M → 0 < A → 0 ≤ R_p →
      f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U →
      (∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ,
        AnalyticOnNhd ℂ (f1ZPiece (Δ μ i) (-((l' + 2 : ℕ) : ℤ))) U) →
      (∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
        ‖Δ μ i (-((l' + 2 : ℕ) : ℤ)) z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) →
      (∀ z ∈ f4Thicken K δ 0, ∀ i : Fin 3, ‖z.2 i‖ ≤ R_p) →
      let M_1 : ℝ := 3 * M * R_p
      let C : ℝ := 3 / rP
      let D : ℝ := max 1 (max A (Real.exp 1 * C / δ))
      ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ,
        ‖f1EulerInnerDrop (Δ μ) r q.1 q.2‖ ≤ f4RelInnerBound M_1 D r) ∧
   (∀ (ι : Type) (S : Set ι) (U K K_1 : Set F1PhasePt) (P : ι → F1DropSym)
      (rY rP M_0 A_0 : ℝ),
      IsOpen U → f1IsConic U → 0 < rY → 0 < rP →
      f4Thicken K rY rP ⊆ K_1 → K_1 ⊆ U →
      (∀ z ∈ K_1, (z.1, -z.2) ∈ K_1) →
      (∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U) →
      f1DropHasUniformGevrey S K_1 P M_0 A_0 →
      f1DropHasUniformGevrey S K (fun μ => f1DropAdjoint (P μ)) M_0 (A_0 + 3 / (rY * rP)))) ∧
  -- (4) Full Lemma F.8 relative existence, uniqueness, unitarity, joint holomorphy & Gevrey-1
  --     bounds for P_μ and P_μ^{-1} = P_μ^*, restriction & finite-jet commutation, and unique gluing.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym),
      IsOpen Ω_μ → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V (ψ μ)) →
      (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f4CoordDiff ψ μ i)) →
      let P : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
      -- (4a) Joint holomorphy and uniform Gevrey-1 bounds for both P_μ and P_μ^{-1} = P_μ^*.
      f4FamilyIsAnalytic 0 Ω_μ U P ∧
      f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) ∧
      -- (4b) Normalization, unitarity, inverse, Ad(P_μ) = ψ_μ, and uniqueness.
      (∀ μ ∈ Ω_μ,
        f1FirstUnitClass U (P μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
        f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
        (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
          f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
        (∀ P' : F1ZSym, f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
          (∀ i : Fin 3,
            f1ZEqOn U (ψ μ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
          f1ZEqOn U P' (P μ))) ∧
      -- (4c) Commutation with spatial/parameter restrictions.
      (∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
        Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
        (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
        ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ)) ∧
      -- (4d) Commutation with finite parameter jets along any holomorphic 1-parameter slice.
      (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
        0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
        (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
        f1JetEqOn N U
          (f4ParamJet N a0 (fun a => P (γ a)))
          (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i))))) ∧
  -- (5) Unique gluing across overlapping parameter/spatial charts and centrality rigidity.
  ((∀ (U : Set F1PhasePt) (Q : F1ZSym),
      f1ZIsFormalAnalytic 0 U Q → f1FirstUnitClass U Q →
      (∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 Q (f1ZCoordY i)) f1ZZero) →
      f1ZEqOn U Q f1ZOne) ∧
   (∀ (ι : Type) (Ω₁ Ω₂ : Set ι) (U₁ U₂ : Set F1PhasePt)
      (ψ : ι → F1ZSym → F1ZSym) (P₁ P₂ : ι → F1ZSym),
      IsOpen (U₁ ∩ U₂) → f1IsConic (U₁ ∩ U₂) →
      (∀ μ ∈ Ω₁ ∩ Ω₂,
        f1ZIsFormalAnalytic 0 (U₁ ∩ U₂) (P₁ μ) ∧ f1FirstUnitClass (U₁ ∩ U₂) (P₁ μ) ∧
        f1ZIsFormalAnalytic 0 (U₁ ∩ U₂) (P₂ μ) ∧ f1FirstUnitClass (U₁ ∩ U₂) (P₂ μ) ∧
        ∀ i : Fin 3,
          f1ZEqOn (U₁ ∩ U₂) (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 (P₁ μ) (f1ZCoordY i)) (f1NormUnitInv (P₁ μ))) ∧
          f1ZEqOn (U₁ ∩ U₂) (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 (P₂ μ) (f1ZCoordY i)) (f1NormUnitInv (P₂ μ)))) →
      ∀ μ ∈ Ω₁ ∩ Ω₂, f1ZEqOn (U₁ ∩ U₂) (P₁ μ) (P₂ μ))) ∧
  -- (6) Non-vacuity witness: concrete nontrivial holomorphic family ψ_μ = Ad(exp(μ / p₀)).
  (∃ (ψ : ℂ → F1ZSym → F1ZSym),
      (∀ μ : ℂ, ∀ V : Set F1PhasePt, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V (ψ μ)) ∧
      (∀ i : Fin 3, f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) f1ConicSector
        (fun μ => f4CoordDiff ψ μ i)) ∧
      ∃ q ∈ f1ConicSector,
        f4CoordDiff ψ 1 0 (-2) q.1 q.2 ≠ 0 ∧
        f1EulerInnerUnit (f4CoordDiff ψ 1) (-1) q.1 q.2 ≠ 0) ∧
  -- (7) Analytic-sheaf companion of Clause (4) taking Gevrey-1 `f1IsLocalOpMap V V (ψ μ) id`
  --     (preserving Clauses 1–6 verbatim for Wave 2C `H2RelInnerContract`, and directly callable
  --     by Wave 3A `T_g_5` and Wave 3B `T_h_4`).
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym),
      IsOpen Ω_μ → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
        f1IsLocalOpMap V V (ψ μ) id) →
      (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f4CoordDiff ψ μ i)) →
      let P : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
      f4FamilyIsAnalytic 0 Ω_μ U P ∧
      f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) ∧
      (∀ μ ∈ Ω_μ,
        f1FirstUnitClass U (P μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
        f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
        (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsAnalytic m U A →
          f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
        (∀ P' : F1ZSym, f1ZIsAnalytic 0 U P' → f1FirstUnitClass U P' →
          (∀ i : Fin 3,
            f1ZEqOn U (ψ μ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
          f1ZEqOn U P' (P μ))) ∧
      (∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
        Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
        (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
        ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ)) ∧
      (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
        0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
        (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
        f1JetEqOn N U
          (f4ParamJet N a0 (fun a => P (γ a)))
          (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i)))))

end ProjectiveTwistorEinsteinGerms.Cards
