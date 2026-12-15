module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.4 Quantitative Weyl–Gevrey Bounds and Interaction Holomorphy
(`T_f_4_weyl_gevrey_bounds_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Clauses (1)–(5) of Theorem F.4 together with formal Weyl conversion composition and joint
holomorphy of `f4ConjDiffCoeff` and `f4WeylInteract` so that `S_f_4_analytic_transport_and_unit_v1_v1`
stays well within Stage-1 memory budgets.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Clauses (1)–(5) of Theorem F.4 together with formal Weyl conversion composition and
joint holomorphy of `f4ConjDiffCoeff` and `f4WeylInteract`. -/
def T_f_4_weyl_gevrey_bounds_v1 : Prop :=
  -- (1) Weyl <-> Normal conversion preserves uniform Gevrey-1 factorial bounds.
  ((∀ r0 k : ℕ, r0.factorial * k.factorial ≤ (r0 + k).factorial) ∧
   (∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (P : ι → F1DropSym) (rY rP M A : ℝ),
      IsOpen U → 0 < rY → 0 < rP →
      f4Thicken K rY rP ⊆ U →
      (∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U) →
      f1DropHasUniformGevrey S (f4Thicken K rY rP) P M A →
      f1DropHasUniformGevrey S K (fun μ => f1WeylToNormal (P μ)) M (A + 3 / (2 * rY * rP)) ∧
      f1DropHasUniformGevrey S K (fun μ => f1NormalToWeyl (P μ)) M (A + 3 / (2 * rY * rP)))) ∧
  -- (2) Weyl commutator expansion D_{l,k}, unique zero-drop term D_{0,1} = X_H,
  --     and differential coefficient bound (eq:gg-op-flow-differential-bound).
  ((∀ (U : Set F1PhasePt) (B P : F1DropSym),
      IsOpen U →
      (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece B r) U) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) →
      (∀ q ∈ U, f1DropWeylComm B P 0 q.1 q.2 = 0) ∧
      (∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f U → ∀ q ∈ U,
        f4WeylDropOp B 0 f q = f1Poisson (f1Piece B 0) f q) ∧
      (∀ (r : ℕ), ∀ q ∈ U,
        f1DropWeylComm B P (r + 1) q.1 q.2 =
          ∑ Δ ∈ Finset.range (r + 1), f4WeylDropOp B Δ (f1Piece P (r - Δ)) q)) ∧
   (∀ (U K : Set F1PhasePt) (B : F1DropSym) (rB M_B A_B : ℝ),
      IsOpen U → 0 < rB → f4Thicken K rB rB ⊆ U →
      (∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece B l) U) →
      f1DropHasGevrey (f4Thicken K rB rB) B M_B A_B →
      ∀ (l k : ℕ), 1 ≤ k → ∀ q ∈ K,
        (∑ a ∈ Finset.range (k + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
              ‖f4WeylCommCoeff B l ![a0, a1, a - a0 - a1]
                ![b0, b1, (k - a) - b0 - b1] q‖) ≤
          M_B * A_B ^ l * (l.factorial : ℝ) * (6 / rB) ^ k)) ∧
  -- (3) Classical change-of-variables bound and conjugated interaction operator bound
  --     (eq:gg-op-flow-interaction-bound).
  ((∀ j k : ℕ, j ≤ k →
      ((k.factorial : ℝ) / (j.factorial : ℝ)) ≤ (2 : ℝ) ^ k * ((k - j).factorial : ℝ)) ∧
   (∀ (U_src U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (f : F1PhasePt → ℂ),
      IsOpen U_src → IsOpen U_big →
      AnalyticOnNhd ℂ Φ U_big → AnalyticOnNhd ℂ f U_src →
      ∀ q ∈ U_big, Φ q ∈ U_src →
      ∀ (α β : Fin 3 → ℕ),
        f4IterYP α β (fun w => f (Φ w)) q =
          ∑ j ∈ Finset.range (f4MultiLen α + f4MultiLen β + 1),
            f4MultiSum6 j fun γY γP =>
              f4CompTaylorCoeff Φ α β γY γP q * f4IterYP γY γP f (Φ q)) ∧
   (∀ (U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (q : F1PhasePt) (ρ M_Φ : ℝ),
      IsOpen U_big → 0 < ρ → 0 ≤ M_Φ →
      AnalyticOnNhd ℂ Φ U_big →
      f4PolyBall q ρ ρ ⊆ U_big →
      (∀ w ∈ f4PolyBall q ρ ρ,
        ‖(Φ w).1 - (Φ q).1‖ ≤ M_Φ ∧ ‖(Φ w).2 - (Φ q).2‖ ≤ M_Φ) →
      ∀ (α β γY γP : Fin 3 → ℕ),
        let k := f4MultiLen α + f4MultiLen β
        let j := f4MultiLen γY + f4MultiLen γP
        (k < j → f4CompTaylorCoeff Φ α β γY γP q = 0) ∧
        (j ≤ k →
          ‖f4CompTaylorCoeff Φ α β γY γP q‖ ≤
            (max 1 (6 * M_Φ) / ρ) ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)))) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
      (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym)
      (δ ρ rB M_Φ M_B A_B : ℝ),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_big) →
      f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB)
        (fun x : ℂ × E => B x.1 x.2) M_B A_B →
      let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ (Δ : ℕ) (f : F1PhasePt → ℂ),
        AnalyticOnNhd ℂ f U_src → ∀ z ∈ U_src,
          f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ f z =
            ∑ j ∈ Finset.range (Δ + 2),
              f4MultiSum6 j fun γY γP =>
                f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ γY γP z * f4IterYP γY γP f z) ∧
      (∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ f4Thicken K_src δ δ, ∀ (Δ j : ℕ), j ≤ Δ + 1 →
        (∑ a ∈ Finset.range (j + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
              ‖f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ
                ![a0, a1, a - a0 - a1] ![b0, b1, (j - a) - b0 - b1] z‖) ≤
          M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ)))) ∧
  -- (4) Elementary factorial and time-simplex budgets
  --     (eq:gg-op-flow-factorial-budget, eq:gg-op-flow-time-budget).
  ((∀ (r0 r n J : ℕ) (s : Fin n → ℕ),
      r0 + (∑ i : Fin n, s i) + J = r + n →
      (r0.factorial : ℝ) * (∏ i : Fin n, ((s i).factorial : ℝ)) * (J.factorial : ℝ) ≤
        ((r + n).factorial : ℝ)) ∧
   (∀ r n : ℕ,
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) =
        (r.factorial : ℝ) * ((r + n).choose r : ℝ) ∧
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) ≤
        (r.factorial : ℝ) * (2 : ℝ) ^ (r + n))) ∧
  -- (5) Theorem F.4 output Gevrey-1 bound (eq:gg-op-flow-output-bound, NO q < 1 condition).
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
      (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym) (P : E → F1DropSym)
      (δ ρ rB M_Φ M_B A_B M_P A_P : ℝ),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) →
      f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB)
        (fun x : ℂ × E => B x.1 x.2) M_B A_B →
      f1DropHasUniformGevrey S (f4Thicken K_src δ δ) P M_P A_P →
      let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
      let D : ℝ := C_1 * max 1 (Real.exp 1 / δ)
      ∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ K_src, ∀ r : ℕ,
        ‖f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) t r z.1 z.2‖ ≤
          M_P * (r.factorial : ℝ) * (f4FlowOutputBase A_P D M_B T) ^ r) ∧
  -- (6) Formal Weyl conversion composition (no Gevrey bounds needed).
  (∀ (c1 c2 : ℂ) (U : Set F1PhasePt), IsOpen U → ∀ (P : F1DropSym),
      (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) → ∀ k : ℕ, ∀ q ∈ U,
        f1DropWeylConv c1 (f1DropWeylConv c2 P) k q.1 q.2 = f1DropWeylConv (c1 + c2) P k q.1 q.2) ∧
  -- (7) Joint holomorphy of `f4ConjDiffCoeff` and `f4WeylInteract`.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big)) →
      ∀ (Δ : ℕ) (γY γP : Fin 3 → ℕ),
        AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
          f4ConjDiffCoeff (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ γY γP x.2.2)
          (D_t ×ˢ Ω_μ ×ˢ U_src)) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym) (P : E → F1DropSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) →
      ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
          (P x.2.1) x.1 r x.2.2.1 x.2.2.2)
        (D_t ×ˢ Ω_μ ×ˢ U_src)))

end ProjectiveTwistorEinsteinGerms.Cards
